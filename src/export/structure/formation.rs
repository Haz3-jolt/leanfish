use super::{Arena, CheckError, Declarations, Expr, ExprId, LevelId, Signature, Unsupported};
use crate::level::Scope;

pub(super) const OUTSIDE: CheckError = Unsupported("structure formation or field");

fn sort(expr: &Expr) -> Result<LevelId, CheckError> {
    match *expr {
        Expr::Sort(level) => Ok(level),
        _ => Err(OUTSIDE),
    }
}

fn parameter(
    arena: &Arena,
    declarations: &Declarations,
    scope: &mut Scope,
    id: ExprId,
) -> Result<usize, CheckError> {
    let Expr::App { function, argument } = *arena.get(id) else {
        return scope.sort(sort(arena.get(id))?);
    };
    let Expr::Const { name, levels } = arena.get(function) else {
        return Err(OUTSIDE);
    };
    let checked = declarations.get(name).ok_or(OUTSIDE)?;
    let Expr::Lam { domain, body } = *arena.get(checked.body.ok_or(OUTSIDE)?) else {
        return Err(OUTSIDE);
    };
    if arena.get(body) != &Expr::BVar(0) {
        return Err(OUTSIDE);
    }
    let domain = sort(arena.get(domain))?;
    let level = sort(arena.get(argument))?;
    let expected =
        scope.with_arguments(&checked.params, levels, |instance| instance.sort(domain))?;
    if expected != scope.sort_type(level)? {
        return Err(OUTSIDE);
    }
    scope.sort(level)
}

struct Fields<'a> {
    arena: &'a Arena,
    declarations: &'a Declarations,
    parameters: Vec<usize>,
    budget: usize,
}

impl Fields<'_> {
    fn infer(
        &mut self,
        scope: &mut Scope,
        id: ExprId,
        lift: usize,
        depth: usize,
    ) -> Result<usize, CheckError> {
        self.budget = self.budget.checked_sub(1).ok_or(OUTSIDE)?;
        if depth > 64 {
            return Err(OUTSIDE);
        }
        match *self.arena.get(id) {
            Expr::BVar(index) => {
                super::schema::parameter_sort(&self.parameters, index, lift).ok_or(OUTSIDE)
            }
            Expr::Sort(level) => scope.sort_type(level),
            Expr::Pi { domain, body } => {
                let domain = self.infer(scope, domain, lift, depth + 1)?;
                let body = self.infer(scope, body, lift + 1, depth + 1)?;
                scope.product_sort(&[domain], body)
            }
            Expr::Const { .. } | Expr::App { .. } => {
                let mut head = id;
                let mut arguments = Vec::new();
                while let Expr::App { function, argument } = *self.arena.get(head) {
                    arguments.push(self.infer(scope, argument, lift, depth + 1)?);
                    head = function;
                }
                let Expr::Const { name, levels } = self.arena.get(head) else {
                    return Err(OUTSIDE);
                };
                let checked = self.declarations.get(name).ok_or(OUTSIDE)?;
                scope.with_arguments(&checked.params, levels, |instance| {
                    let mut ty = checked.ty;
                    for argument in arguments.into_iter().rev() {
                        let Expr::Pi { domain, body } = *self.arena.get(ty) else {
                            return Err(OUTSIDE);
                        };
                        if instance.sort(sort(self.arena.get(domain))?)? != argument {
                            return Err(OUTSIDE);
                        }
                        ty = body;
                    }
                    instance.sort(sort(self.arena.get(ty))?)
                })
            }
            Expr::Lam { .. } | Expr::Let { .. } | Expr::Proj { .. } => Err(OUTSIDE),
        }
    }
}

pub(super) struct Telescope {
    pub parameters: Vec<ExprId>,
    pub fields: Vec<ExprId>,
    pub output: ExprId,
    pub result: LevelId,
}

pub(super) fn telescope<'a>(
    read: impl Fn(ExprId) -> &'a Expr,
    mut ty: ExprId,
    mut output: ExprId,
) -> Result<Telescope, CheckError> {
    let mut parameters = Vec::new();
    while let Expr::Pi { domain, body } = *read(ty) {
        let Expr::Pi {
            domain: annotation,
            body: rest,
        } = *read(output)
        else {
            return Err(OUTSIDE);
        };
        if read(domain) != read(annotation) {
            return Err(OUTSIDE);
        }
        parameters.push(domain);
        ty = body;
        output = rest;
    }
    let result = sort(read(ty))?;
    let mut fields = Vec::new();
    while let Expr::Pi { domain, body } = *read(output) {
        fields.push(domain);
        output = body;
    }
    Ok(Telescope {
        parameters,
        fields,
        output,
        result,
    })
}

impl Telescope {
    pub(super) fn check_sorts<Scope>(
        &self,
        scope: &mut Scope,
        universe: usize,
        one: usize,
        mut infer: impl FnMut(&mut Scope, ExprId, usize) -> Result<usize, CheckError>,
        mut product: impl FnMut(&mut Scope, &[usize], usize) -> Result<usize, CheckError>,
    ) -> Result<(), CheckError> {
        if product(scope, &[universe], one)? != universe {
            return Err(OUTSIDE);
        }
        for (lift, &domain) in self.fields.iter().enumerate() {
            let field = infer(scope, domain, lift)?;
            if product(scope, &[field], universe)? != universe {
                return Err(OUTSIDE);
            }
        }
        Ok(())
    }
}

pub(super) fn check(
    arena: &Arena,
    declarations: &Declarations,
    family: &Signature,
    constructor: &Signature,
) -> Result<Telescope, CheckError> {
    let mut scope = Scope::new(&arena.levels, &family.params)?;
    let telescope = telescope(|id| arena.get(id), family.ty, constructor.ty)?;
    let mut context = Fields {
        arena,
        declarations,
        parameters: telescope
            .parameters
            .iter()
            .map(|&domain| parameter(arena, declarations, &mut scope, domain))
            .collect::<Result<_, _>>()?,
        budget: 4096,
    };
    let universe = scope.sort(telescope.result)?;
    let one = scope.sort_type(LevelId::ZERO)?;
    telescope.check_sorts(
        &mut scope,
        universe,
        one,
        |scope, domain, lift| context.infer(scope, domain, lift, 0),
        Scope::product_sort,
    )?;
    Ok(telescope)
}
