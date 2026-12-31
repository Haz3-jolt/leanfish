use super::{Conversion, proof_irrelevance};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::BinderType::{self, Sort, Var};
use crate::kernel::tests::Terms;
use crate::kernel::{infer, type_universe};
use crate::level::{Level, LevelId, Scope};
use crate::term::{Arena, Expr, ExprId};

struct Simple<'arena> {
    arena: &'arena Arena,
    scope: Scope<'arena>,
    locals: Vec<BinderType>,
}

impl Conversion for Simple<'_> {
    type Term = ExprId;
    type Ty = Vec<BinderType>;

    fn infer(&mut self, term: ExprId) -> Result<Self::Ty, CheckError> {
        infer::<false>(self.arena, term, self.locals.clone(), &mut self.scope)
    }

    fn is_prop(&mut self, ty: &Self::Ty) -> Result<bool, CheckError> {
        let [Var(index), domains @ ..] = ty.as_slice() else {
            return Ok(false);
        };
        let mut locals = self.locals.clone();
        locals.extend(domains.iter().rev());
        Ok(type_universe(&locals, *index)? == 0)
    }

    fn convertible(&mut self, left: &Self::Ty, right: &Self::Ty) -> Result<bool, CheckError> {
        Ok(left == right)
    }
}

impl Terms {
    fn compare_proofs(
        &self,
        locals: &[BinderType],
        left: ExprId,
        right: ExprId,
    ) -> Result<bool, CheckError> {
        let mut context = Simple {
            arena: &self.arena,
            scope: Scope::new(&self.arena.levels, &[])?,
            locals: locals.to_vec(),
        };
        proof_irrelevance(&mut context, left, right)
    }

    fn lambda(&mut self, domain: ExprId, body: ExprId) -> ExprId {
        self.add(Expr::Lam { domain, body })
    }
}

#[test]
fn proof_arguments_depend_on_local_types() {
    let mut terms = Terms::default();
    let newest = terms.add(Expr::BVar(0));
    let older = terms.add(Expr::BVar(1));
    for (locals, expected) in [
        (&[Sort(0), Var(0), Var(1)][..], true),
        (&[Sort(1), Var(0), Var(1)], false),
        (&[Sort(0), Sort(0)], false),
        (&[Sort(0), Sort(0), Var(1), Var(1)], false),
        (&[Sort(0), Sort(0), Var(1), Var(2)], true),
    ] {
        assert_eq!(terms.compare_proofs(locals, newest, older), Ok(expected));
        assert_eq!(terms.compare_proofs(locals, older, newest), Ok(expected));
    }
    assert_eq!(
        terms.compare_proofs(&[Sort(0)], newest, older),
        Err(Invalid("unbound variable"))
    );
}

#[test]
fn proofs_under_binders() {
    let mut terms = Terms::default();
    let newest = terms.add(Expr::BVar(0));
    let older = terms.add(Expr::BVar(1));
    let prop = terms.add(Expr::BVar(2));
    let identity = terms.lambda(prop, newest);
    let constant = terms.lambda(prop, older);
    for (sort, expected) in [(0, true), (1, false)] {
        let locals = [Sort(sort), Var(0), Var(1)];
        assert_eq!(
            terms.compare_proofs(&locals, identity, constant),
            Ok(expected)
        );
    }
    let blocked = terms.add(Expr::Pi {
        domain: prop,
        body: prop,
    });
    assert_eq!(
        terms.compare_proofs(&[Sort(0), Var(0), Var(1)], older, blocked),
        Err(Unsupported("product as a term"))
    );
}

#[test]
fn instantiation_changes_the_proposition() {
    let mut terms = Terms::default();
    let prop = terms.add(Expr::Sort(LevelId::ZERO));
    let newest = terms.add(Expr::BVar(0));
    let older = terms.add(Expr::BVar(1));
    let parameter = terms.add(Expr::BVar(2));
    let identity = terms.lambda(newest, newest);
    let polymorphic = terms.lambda(prop, identity);
    let specialized = terms.add(Expr::App {
        function: polymorphic,
        argument: parameter,
    });
    let applied = terms.add(Expr::App {
        function: specialized,
        argument: newest,
    });
    let same = [Sort(0), Var(0), Var(1)];
    assert_eq!(terms.compare_proofs(&same, applied, older), Ok(true));
    let different = [Sort(0), Sort(0), Var(1), Var(1)];
    assert_eq!(terms.compare_proofs(&different, applied, older), Ok(false));
    let ill_typed = [Sort(0), Sort(0), Var(0), Var(2)];
    assert_eq!(
        terms.compare_proofs(&ill_typed, applied, older),
        Err(Invalid("argument type mismatch"))
    );
}

#[test]
fn normalized_sorts_under_three_binders() {
    let mut terms = Terms::default();
    let zero = LevelId::ZERO;
    let levels = &mut terms.arena.levels;
    let one = levels.push(1, Level::Succ(zero)).unwrap();
    let reduced = levels.push(2, Level::IMax(one, zero)).unwrap();
    let newest = terms.add(Expr::BVar(0));
    let older = terms.add(Expr::BVar(1));
    let mut projection = |level, body| {
        let sort = terms.add(Expr::Sort(level));
        [older, newest, sort]
            .into_iter()
            .fold(body, |body, domain| terms.lambda(domain, body))
    };
    let first = projection(zero, older);
    let second = projection(reduced, newest);
    let data_first = projection(one, older);
    let data_second = projection(one, newest);
    assert_eq!(terms.compare_proofs(&[], first, second), Ok(true));
    assert_eq!(
        terms.compare_proofs(&[], data_first, data_second),
        Ok(false)
    );
}
