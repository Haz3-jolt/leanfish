use super::{Arena, CheckError, Declarations, Expr, ExprId, LevelId, Signature, Unsupported};
use crate::level::Scope;

pub(super) const OUTSIDE: CheckError = Unsupported("structure formation or field");

fn sort(arena: &Arena, id: ExprId) -> Result<LevelId, CheckError> {
    match *arena.get(id) {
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
        return scope.sort(sort(arena, id)?);
    };
    let Expr::Const { name, levels } = arena.get(function) else {
        return Err(OUTSIDE);
    };
    let checked = declarations.get(name).ok_or(OUTSIDE)?;
    let domain = checked.identity_domain.ok_or(OUTSIDE)?;
    let level = sort(arena, argument)?;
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
                        if instance.sort(sort(self.arena, domain)?)? != argument {
                            return Err(OUTSIDE);
                        }
                        ty = body;
                    }
                    instance.sort(sort(self.arena, ty)?)
                })
            }
            Expr::Lam { .. } => Err(OUTSIDE),
        }
    }
}

pub(super) struct Telescope {
    pub parameters: Vec<ExprId>,
    pub fields: Vec<ExprId>,
    pub output: ExprId,
    pub result: LevelId,
}

pub(super) fn check(
    arena: &Arena,
    declarations: &Declarations,
    family: &Signature,
    constructor: &Signature,
) -> Result<Telescope, CheckError> {
    let mut scope = Scope::new(&arena.levels, &family.params)?;
    let mut context = Fields {
        arena,
        declarations,
        parameters: Vec::new(),
        budget: 4096,
    };
    let mut parameters = Vec::new();
    let mut ty = family.ty;
    let mut output = constructor.ty;
    while let Expr::Pi { domain, body } = *arena.get(ty) {
        let Expr::Pi {
            domain: annotation,
            body: rest,
        } = *arena.get(output)
        else {
            return Err(OUTSIDE);
        };
        if arena.get(domain) != arena.get(annotation) {
            return Err(OUTSIDE);
        }
        context
            .parameters
            .push(parameter(arena, declarations, &mut scope, domain)?);
        parameters.push(domain);
        ty = body;
        output = rest;
    }
    let result = sort(arena, ty)?;
    let universe = scope.sort(result)?;
    let one = scope.sort_type(LevelId::ZERO)?;
    if scope.product_sort(&[universe], one)? != universe {
        return Err(OUTSIDE);
    }
    let mut fields = Vec::new();
    while let Expr::Pi { domain, body } = *arena.get(output) {
        let field = context.infer(&mut scope, domain, fields.len(), 0)?;
        if scope.product_sort(&[field], universe)? != universe {
            return Err(OUTSIDE);
        }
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
