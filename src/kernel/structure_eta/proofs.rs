use super::*;
use crate::term::{Arena, Expr};

struct Model {
    guard: ConversionGuard,
    spine: Option<Constructor>,
    record: Option<VerifiedInstance>,
    terms: [ExprId; 3],
    convertible: [bool; 3],
    calls: usize,
}

impl Model {
    fn new() -> Self {
        let mut arena = Arena::default();
        let parameter = arena.push(0, Expr::BVar(0)).unwrap();
        let first = arena.push(1, Expr::BVar(1)).unwrap();
        let last = arena.push(2, Expr::BVar(2)).unwrap();
        Self {
            guard: ConversionGuard {
                remaining: 1,
                active: Vec::with_capacity(2),
            },
            spine: Some(Constructor {
                family: NameId(1),
                name: NameId(2),
                levels: vec![0],
                arguments: vec![parameter, first, last],
            }),
            record: Some(VerifiedInstance {
                family: NameId(1),
                constructors: vec![NameId(2)],
                indices: 0,
                recursive: false,
                levels: vec![0],
                parameters: vec![(last, first)],
                domains: vec![parameter, first],
            }),
            terms: [parameter, first, last],
            convertible: [true; 3],
            calls: 0,
        }
    }
}

impl StructureConversion for Model {
    fn guard(&mut self) -> &mut ConversionGuard {
        &mut self.guard
    }

    fn constructor(&mut self, term: ExprId) -> Result<Option<Constructor>, CheckError> {
        if term == self.terms[0] {
            Ok(self.spine.take())
        } else {
            Ok(None)
        }
    }

    fn instance(&mut self, receiver: ExprId) -> Result<Option<VerifiedInstance>, CheckError> {
        assert_eq!(receiver, self.terms[1]);
        Ok(self.record.take())
    }

    fn field(
        &mut self,
        instance: &VerifiedInstance,
        receiver: ExprId,
        index: usize,
    ) -> Result<(ExprId, ExprId), CheckError> {
        assert_eq!(receiver, self.terms[1]);
        assert_eq!(index + 1, self.calls);
        Ok((instance.domains[index], self.terms[(index + 2) % 3]))
    }

    fn convert(&mut self, ty: ExprId, left: ExprId, right: ExprId) -> Result<bool, CheckError> {
        let position = self.calls;
        self.calls += 1;
        assert_eq!(ty, self.terms[(position + 2) % 3]);
        assert_eq!(left, self.terms[position]);
        assert_eq!(right, self.terms[(position + 1) % 3]);
        Ok(self.convertible[position])
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn exact_instance() {
    let mut model = Model::new();
    let [left, right, extra] = model.terms;
    let family: u32 = kani::any();
    let constructor: u32 = kani::any();
    let level: usize = kani::any();
    let indices: usize = kani::any();
    let recursive: bool = kani::any();
    let count: usize = kani::any();
    let arity: usize = kani::any();
    kani::assume(count <= 2 && arity <= 4);
    let spine = model.spine.as_mut().unwrap();
    spine.family = NameId(family);
    spine.name = NameId(constructor);
    spine.levels[0] = level;
    spine.arguments = vec![left, right, extra, extra];
    spine.arguments.truncate(arity);
    let record = model.record.as_mut().unwrap();
    record.indices = indices;
    record.recursive = recursive;
    record.constructors = vec![NameId(2), NameId(3)];
    record.constructors.truncate(count);
    let accepted = structure_eta(&mut model, left, right).unwrap();
    let eligible = indices == 0 && !recursive && count == 1;
    let matches = family == 1 && constructor == 2 && level == 0 && arity == 3;
    assert_eq!(accepted, eligible && matches);
    kani::cover!(accepted);
    kani::cover!(!accepted && matches && indices == 1 && count == 1 && !recursive);
    kani::cover!(
        !accepted && eligible && arity == 4 && family == 1 && constructor == 2 && level == 0
    );
}

#[kani::proof]
#[kani::unwind(4)]
fn typed_fields() {
    let mut model = Model::new();
    let [left, right, _] = model.terms;
    let parameter = kani::any();
    let first = kani::any();
    let last = kani::any();
    model.convertible = [parameter, first, last];
    let reversed: bool = kani::any();
    let result = if reversed {
        structure_eta(&mut model, right, left)
    } else {
        structure_eta(&mut model, left, right)
    };
    assert_eq!(result, Ok(parameter && first && last));
    assert_eq!(
        model.calls,
        1 + usize::from(parameter) + usize::from(parameter && first)
    );
    kani::cover!(result == Ok(true) && reversed);
    kani::cover!(result == Ok(false) && parameter && first);
    kani::cover!(result == Ok(false) && !parameter && first && last);
}

#[kani::proof]
#[kani::unwind(4)]
fn bounded_reentry() {
    let mut model = Model::new();
    let [left, right, other] = model.terms;
    let fuel: usize = kani::any();
    let repeated: bool = kani::any();
    let reverse: bool = kani::any();
    let term = if repeated { left } else { other };
    let prior = if reverse {
        (right, term)
    } else {
        (term, right)
    };
    model.guard.remaining = fuel;
    model.guard.active.push(prior);
    let result = structure_eta(&mut model, left, right);
    assert_eq!(model.guard.active.len(), 1);
    assert_eq!(model.guard.active[0], prior);
    if repeated || fuel == 0 {
        assert!(matches!(result, Err(Unsupported(_))));
        assert_eq!(model.calls, 0);
        assert_eq!(model.guard.remaining, fuel);
    } else {
        assert_eq!(result, Ok(true));
        assert_eq!(model.guard.remaining, fuel - 1);
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err() && reverse && repeated && fuel > 0);
    kani::cover!(result.is_err() && !repeated && fuel == 0);
}
