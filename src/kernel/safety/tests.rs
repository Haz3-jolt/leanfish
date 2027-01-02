use super::*;
use crate::export::{Decoder, Record};
use crate::kernel::{Declarations, Judgment, PrefixCache, check_declaration};
use crate::term::{Arena, Expr, NameId};

fn identity() -> (Arena, Theorem) {
    let mut arena = Arena::default();
    let declarations = Declarations::new();
    let mut decoder =
        Decoder::new(include_bytes!("../../../tests/fixtures/safety.ndjson").as_slice());
    loop {
        let record = decoder
            .next_record(&mut arena, &declarations)
            .unwrap()
            .unwrap();
        if let Record::Definition(decl) = record {
            return (arena, decl);
        }
    }
}

fn check_identity(arena: &Arena, candidate: &Theorem, rule: Rule) -> Result<(), CheckError> {
    let mut cache = PrefixCache::default();
    let judgment = match rule {
        Rule::Theorem => Judgment::Theorem(&mut cache),
        Rule::Definition | Rule::OpaqueWitness => Judgment::Definition,
    };
    check_declaration(arena, candidate, &Declarations::new(), judgment, true)
}

fn checked(rule: Rule) -> Entry {
    let (arena, decl) = identity();
    Entry::publish(
        decl,
        rule,
        |_| [],
        |candidate| check_identity(&arena, candidate, rule),
    )
    .unwrap()
}

fn reference(
    name: u32,
    rule: Rule,
    dependency: &Entry,
    in_type: bool,
) -> Result<Entry, CheckError> {
    let (mut arena, mut candidate) = identity();
    candidate.name = NameId(name);
    let site = arena.push(7, Expr::BVar(0)).unwrap();
    if in_type {
        candidate.ty = site;
    } else {
        candidate.value = site;
    }
    Entry::publish(
        candidate,
        rule,
        |root| (root == site).then_some(Ok(dependency)),
        |_| Ok(()),
    )
}

#[test]
fn safety_entry_permissions() {
    let (_, decl) = identity();
    for rule in [Rule::Definition, Rule::Theorem, Rule::OpaqueWitness] {
        let entry = checked(rule);
        assert_eq!(entry.safe_signature(), Ok(decl.ty));
        assert_eq!(
            entry.delta_body(),
            matches!(rule, Rule::Definition).then_some(decl.value)
        );
    }
    for denial in [Denial::Unsafe, Denial::UnverifiedPartial] {
        let entry = Entry::quarantine(identity().1, denial);
        assert!(entry.safe_signature().is_err());
        assert_eq!(entry.delta_body(), None);
    }
}

#[test]
fn safe_dependency_chain() {
    let root = checked(Rule::Definition);
    let alias = reference(4, Rule::Definition, &root, false).unwrap();
    let theorem = reference(5, Rule::Theorem, &alias, false).unwrap();
    assert!(theorem.safe_signature().is_ok());
    assert_eq!(theorem.delta_body(), None);
}

#[test]
fn unsafe_direct_dependency() {
    let safe = checked(Rule::Definition);
    let denied = Entry::quarantine(identity().1, Denial::Unsafe);
    for in_type in [true, false] {
        assert!(reference(4, Rule::Theorem, &safe, in_type).is_ok());
        assert_eq!(
            reference(4, Rule::Theorem, &denied, in_type).unwrap_err(),
            Invalid("unsafe declaration dependency")
        );
    }
}

#[test]
fn unsafe_transitive_dependency() {
    let mut prefix = vec![checked(Rule::Definition)];
    let (_, mut unsafe_decl) = identity();
    unsafe_decl.name = NameId(6);
    let denied = Entry::quarantine(unsafe_decl, Denial::Unsafe);
    prefix.push(reference(4, Rule::Definition, &prefix[0], false).unwrap());
    for _ in 0..2 {
        assert!(reference(5, Rule::Theorem, &prefix[1], false).is_ok());
        let (_, mut candidate) = identity();
        candidate.name = NameId(7);
        let value = candidate.value;
        let alias = Entry::publish(
            candidate,
            Rule::Definition,
            |root| {
                [
                    Ok(&prefix[1]),
                    Ok(if root == value { &denied } else { &prefix[0] }),
                ]
            },
            |_| panic!("typing reached after forbidden dependency"),
        );
        let publication = alias.map(|entry| prefix.push(entry));
        assert_eq!(publication, Err(Invalid("unsafe declaration dependency")));
        assert_eq!(prefix.len(), 2);
    }
}

#[test]
fn partial_signature_only() {
    let opaque = checked(Rule::OpaqueWitness);
    assert!(reference(4, Rule::Theorem, &opaque, false).is_ok());
    let alias = reference(4, Rule::Definition, &opaque, false).unwrap();
    let exposed = alias.delta_body().and_then(|reference| {
        assert_ne!(reference, opaque.declaration.value);
        opaque.delta_body()
    });
    assert_eq!(exposed, None);
    let (arena, mut bad) = identity();
    bad.value = bad.ty;
    assert!(
        Entry::publish(
            bad,
            Rule::OpaqueWitness,
            |_| [],
            |decl| check_identity(&arena, decl, Rule::OpaqueWitness)
        )
        .is_err()
    );
}

#[test]
fn partial_loop_never_proves_theorem() {
    let raw = Entry::quarantine(identity().1, Denial::UnverifiedPartial);
    let self_reference = reference(raw.declaration.name.0, Rule::OpaqueWitness, &raw, false);
    assert_eq!(
        self_reference.unwrap_err(),
        Unsupported("unverified partial interface")
    );
    for rule in [Rule::Definition, Rule::Theorem, Rule::OpaqueWitness] {
        assert_eq!(
            reference(4, rule, &raw, false).unwrap_err(),
            Unsupported("unverified partial interface")
        );
    }
    assert_eq!(raw.delta_body(), None);
}

#[test]
fn missing_implicit_dependency() {
    let result = Entry::publish(
        identity().1,
        Rule::Theorem,
        |_| [Err(Unsupported("missing checked prelude"))],
        |_| Ok(()),
    );
    assert_eq!(result.unwrap_err(), Unsupported("missing checked prelude"));
}
