use super::*;
use crate::term::{Arena, Expr};
use Symbol::*;
use std::sync::LazyLock;

enum Symbol {
    Built,
    Receiver,
    Universe,
    Parameter,
    Value,
    Last,
    ParameterAlias,
    LastAlias,
    LastType,
    OpenDomain,
    Other,
}

fn id(symbol: Symbol) -> ExprId {
    static TERMS: LazyLock<Arena> = LazyLock::new(|| {
        let mut arena = Arena::default();
        for slot in 0..=Other as u32 {
            arena.push(slot, Expr::BVar(slot as usize)).unwrap();
        }
        arena
    });
    TERMS.resolve(symbol as u32).unwrap()
}

#[derive(PartialEq)]
enum Obstacle {
    None,
    Metadata,
    Inference,
    Substitution,
    Conversion,
    Reenter,
}

struct Example {
    guard: ConversionGuard,
    spine: Constructor,
    record: VerifiedInstance,
    projections: Vec<(ExprId, ExprId)>,
    queried: Vec<usize>,
    obstacle: Obstacle,
    function: bool,
}

impl Example {
    fn parcel() -> Self {
        Self {
            guard: ConversionGuard {
                remaining: 8,
                active: vec![],
            },
            spine: Constructor {
                family: NameId(1),
                name: NameId(2),
                levels: vec![0],
                arguments: vec![id(Parameter), id(Value)],
            },
            record: VerifiedInstance {
                family: NameId(1),
                constructors: vec![NameId(2)],
                indices: 0,
                recursive: false,
                levels: vec![0],
                parameters: vec![(id(Universe), id(Parameter))],
                domains: vec![id(Parameter)],
            },
            projections: vec![(id(Parameter), id(Value))],
            queried: vec![],
            obstacle: Obstacle::None,
            function: false,
        }
    }

    fn check(&mut self) -> Result<bool, CheckError> {
        structure_eta(self, id(Built), id(Receiver))
    }
}

impl StructureConversion for Example {
    fn guard(&mut self) -> &mut ConversionGuard {
        &mut self.guard
    }

    fn constructor(&mut self, term: ExprId) -> Result<Option<Constructor>, CheckError> {
        if self.obstacle == Obstacle::Metadata {
            return Err(Unsupported("constructor metadata"));
        }
        Ok((term == id(Built)).then(|| self.spine.clone()))
    }

    fn instance(&mut self, receiver: ExprId) -> Result<Option<VerifiedInstance>, CheckError> {
        assert_eq!(receiver, id(Receiver));
        if self.obstacle == Obstacle::Inference {
            return Err(Unsupported("receiver inference"));
        }
        Ok((!self.function).then(|| self.record.clone()))
    }

    fn field(
        &mut self,
        instance: &VerifiedInstance,
        receiver: ExprId,
        index: usize,
    ) -> Result<(ExprId, ExprId), CheckError> {
        assert_eq!(receiver, id(Receiver));
        assert_eq!(instance.domains, self.record.domains);
        self.queried.push(index);
        if self.obstacle == Obstacle::Substitution {
            return Err(Unsupported("field substitution"));
        }
        Ok(self.projections[index])
    }

    fn convert(&mut self, ty: ExprId, left: ExprId, right: ExprId) -> Result<bool, CheckError> {
        match self.obstacle {
            Obstacle::Conversion => return Err(Unsupported("typed conversion")),
            Obstacle::Reenter => return structure_eta(self, id(Receiver), id(Built)),
            _ => {}
        }
        let normalize = |term| {
            if term == id(ParameterAlias) {
                id(Parameter)
            } else if term == id(LastAlias) {
                id(Last)
            } else {
                term
            }
        };
        let expected = if right == id(Parameter) {
            id(Universe)
        } else if right == id(Value) {
            id(Parameter)
        } else {
            id(LastType)
        };
        Ok(ty == expected && normalize(left) == right)
    }
}

#[test]
fn structure_eta_reconstructs_record() {
    let mut example = Example::parcel();
    assert_eq!(example.check(), Ok(true));
    assert_eq!(
        structure_eta(&mut example, id(Receiver), id(Built)),
        Ok(true)
    );
    assert_eq!(example.queried, [0, 0]);
    assert_eq!(
        structure_eta(&mut example, id(Receiver), id(Receiver)),
        Ok(false)
    );
}

#[test]
fn structure_eta_checks_instance() {
    let mut example = Example::parcel();
    example.spine.family = NameId(9);
    assert_eq!(example.check(), Ok(false));
    example.spine.family = NameId(1);
    example.spine.name = NameId(9);
    assert_eq!(example.check(), Ok(false));
    example.spine.name = NameId(2);
    example.spine.levels = vec![1];
    assert_eq!(example.check(), Ok(false));
    example.spine.levels = vec![0];
    example.spine.arguments[0] = id(Other);
    assert_eq!(example.check(), Ok(false));
    assert!(example.queried.is_empty());
    example.spine.arguments[0] = id(ParameterAlias);
    assert_eq!(example.check(), Ok(true));
}

#[test]
fn structure_eta_requires_saturation() {
    let mut example = Example::parcel();
    example.spine.arguments.push(id(Last));
    assert_eq!(example.check(), Ok(false));
    example.spine.arguments.truncate(1);
    assert_eq!(example.check(), Ok(false));
    example.spine.arguments.clear();
    assert_eq!(example.check(), Ok(false));
    assert!(example.queried.is_empty());
}

#[test]
fn structure_eta_checks_every_field() {
    let mut example = Example::parcel();
    example.record.domains.push(id(OpenDomain));
    example.projections.push((id(LastType), id(Last)));
    example.spine.arguments.push(id(LastAlias));
    assert_eq!(example.check(), Ok(true));
    assert_eq!(example.queried, [0, 1]);
    example.spine.arguments.swap(1, 2);
    assert_eq!(example.check(), Ok(false));
    example.spine.arguments.swap(1, 2);
    example.spine.arguments[2] = id(Value);
    assert_eq!(example.check(), Ok(false));
    example.spine.arguments[2] = id(Last);
    example.projections[1].0 = id(Parameter);
    assert_eq!(example.check(), Ok(false));
}

#[test]
fn structure_eta_refuses_indexed_singleton() {
    let mut example = Example::parcel();
    example.record.indices = 1;
    assert_eq!(example.check(), Ok(false));
    assert!(example.queried.is_empty());
}

#[test]
fn structure_eta_requires_verified_eligibility() {
    let mut example = Example::parcel();
    example.record.recursive = true;
    assert_eq!(example.check(), Ok(false));
    example.record.recursive = false;
    example.record.constructors.push(NameId(3));
    assert_eq!(example.check(), Ok(false));
    example.record.constructors.clear();
    assert_eq!(example.check(), Ok(false));
    assert!(example.queried.is_empty());
}

#[test]
fn structure_eta_alias_terminates() {
    let mut alias = Example::parcel();
    alias.function = true;
    alias.spine.arguments.truncate(1);
    assert_eq!(
        structure_eta(&mut alias, id(Receiver), id(Built)),
        Ok(false)
    );
    assert!(alias.queried.is_empty());
    let mut example = Example::parcel();
    example.obstacle = Obstacle::Reenter;
    assert!(matches!(example.check(), Err(Unsupported(_))));
    assert_eq!(example.guard.remaining, 7);
    assert!(example.guard.active.is_empty());
    example.obstacle = Obstacle::None;
    example.guard.remaining = 1;
    assert_eq!(example.check(), Ok(true));
    assert!(matches!(example.check(), Err(Unsupported(_))));
}

#[test]
fn structure_eta_missing_prerequisites() {
    let mut example = Example::parcel();
    for obstacle in [
        Obstacle::Metadata,
        Obstacle::Inference,
        Obstacle::Substitution,
        Obstacle::Conversion,
    ] {
        example.obstacle = obstacle;
        assert!(matches!(example.check(), Err(Unsupported(_))));
        assert!(example.guard.active.is_empty());
    }
}

#[test]
fn structure_eta_lean_differential() {
    let mut example = Example::parcel();
    let rebuilt = example.check().unwrap();
    example.spine.arguments[1] = id(Other);
    let unequal = example.check().unwrap();
    assert_eq!(example.queried, [0, 0]);
    example.spine.arguments[1] = id(Value);
    example.record.indices = 1;
    let indexed = example.check().unwrap();
    assert_eq!(example.queried, [0, 0]);
    assert_eq!([rebuilt, unequal, indexed], [true, false, false]);
    println!("eta: rebuilt={rebuilt} unequal={unequal} indexed={indexed}");
}
