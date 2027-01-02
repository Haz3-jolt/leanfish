use super::*;

fn prelude() -> CheckedStrings {
    let string = kani::any();
    let bytes = kani::any();
    kani::assume(string != bytes);
    CheckedStrings {
        string,
        bytes,
        ids: BTreeMap::new(),
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn scalar_and_typing() {
    let scalar: char = kani::any();
    let code = u32::from(scalar);
    let mut checked = prelude();
    let available: bool = kani::any();
    let index: u32 = kani::any();
    let mut key = None;
    let result = decode(
        available.then_some(&mut checked),
        String::from(scalar),
        |_, bytes| {
            key = Some(bytes);
            index
        },
    );
    if !available {
        assert!(matches!(result, Err(Unsupported(_))));
        assert!(key.is_none());
        kani::cover!(code > 0xffff);
        return;
    }
    assert!(matches!(result, Ok(Expr::Text(id)) if id == index));
    let bytes = key.unwrap();
    let (length, prefix) = match code {
        0..=0x7f => (1, 0),
        0x80..=0x7ff => (2, 0xc0),
        0x800..=0xffff => (3, 0xe0),
        _ => (4, 0xf0),
    };
    assert_eq!(bytes.len(), length);
    let mut rest = code;
    for position in (1..length).rev() {
        assert_eq!(u32::from(bytes[position]), 0x80 | (rest & 63));
        rest >>= 6;
    }
    assert_eq!(u32::from(bytes[0]), prefix | rest);
    kani::cover!(code == 0);
    kani::cover!(code == 0xe9);
    kani::cover!(code == 0x10ffff);
}

#[kani::proof]
#[kani::unwind(24)]
fn constructor() {
    use crate::term::{ConstructorInfo, InductiveInfo};
    let targets: [NameId; 3] = kani::any();
    let mut arena = Arena::default();
    let extra: bool = kani::any();
    let argument: usize = kani::any();
    let mut constant =
        |index, name, levels| arena.push(index, Expr::Const { name, levels }).unwrap();
    let bytes = constant(0, targets[0], Box::new([]));
    let valid = constant(1, targets[1], Box::new([]));
    let string = constant(
        2,
        targets[2],
        if extra {
            Box::new([LevelId::ZERO])
        } else {
            Box::new([])
        },
    );
    let variable = arena.push(3, Expr::BVar(argument)).unwrap();
    let proof = arena
        .push(
            4,
            Expr::App {
                function: valid,
                argument: variable,
            },
        )
        .unwrap();
    let body = arena
        .push(
            5,
            Expr::Pi {
                domain: proof,
                body: string,
            },
        )
        .unwrap();
    let ty = arena
        .push(
            6,
            Expr::Pi {
                domain: bytes,
                body,
            },
        )
        .unwrap();
    let decl = Signature {
        name: NameId(4),
        ty,
        params: vec![],
        inductive: None,
        body: None,
        recursor: None,
    };
    let resolve = |parent: NameId, path: &str| match (parent.0, path) {
        (0, "ByteArray") => Some(NameId(1)),
        (0, "ByteArray.IsValidUTF8") => Some(NameId(2)),
        (0, "String") => Some(NameId(3)),
        (3, "ofByteArray") => Some(NameId(4)),
        _ => None,
    };
    let present: bool = kani::any();
    let fields: usize = kani::any();
    let eta: bool = kani::any();
    let projections: bool = kani::any();
    let in_type: bool = kani::any();
    let one = arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap();
    let sort = arena
        .push(7, Expr::Sort(if in_type { one } else { LevelId::ZERO }))
        .unwrap();
    let name = NameId(3);
    let owner = Signature {
        name,
        ty: sort,
        params: vec![],
        body: None,
        recursor: None,
        inductive: Some(Box::new(InductiveInfo {
            family: name,
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            has_projections: projections,
            has_eta: eta,
            k: false,
            constructors: vec![ConstructorInfo {
                name: decl.name,
                num_fields: fields,
                rhs: None,
            }],
        })),
    };
    let lookup = |id| match id {
        NameId(3) => Some(&owner),
        NameId(4) if present => Some(&decl),
        _ => None,
    };
    let schema = Schema {
        resolve,
        arena: &arena,
        lookup,
    };
    let exact = targets == [NameId(1), NameId(2), NameId(3)]
        && !extra
        && argument == 0
        && present
        && fields == 2
        && eta
        && projections
        && in_type;
    assert_eq!(schema.string(), exact.then_some(name));
    kani::cover!(exact);
    kani::cover!(!exact && argument == 1);
    kani::cover!(!exact && extra);
    kani::cover!(!exact && fields == 0 && present);
}

#[kani::proof]
#[kani::unwind(24)]
fn encoder() {
    use crate::term::model_expr_id as id;
    let present: bool = kani::any();
    let byte: NameId = kani::any();
    let index: usize = kani::any();
    let nil: NameId = kani::any();
    let name = NameId(5);
    let resolve = |_: NameId, path: &str| match path {
        "Char" => Some(NameId(1)),
        "UInt8" => Some(NameId(2)),
        "List" => Some(NameId(3)),
        "List.nil" => Some(NameId(4)),
        "String.utf8EncodeChar" => Some(name),
        _ => None,
    };
    let monomorphic = |name| Expr::Const {
        name,
        levels: Box::new([]),
    };
    let list_const = |name| Expr::Const {
        name,
        levels: Box::new([LevelId::ZERO]),
    };
    let app = |function, argument| Expr::App {
        function: id(function),
        argument: id(argument),
    };
    let arena = Arena::model(vec![
        monomorphic(NameId(1)),
        monomorphic(byte),
        list_const(NameId(3)),
        list_const(nil),
        app(2, 1),
        app(3, 1),
        Expr::BVar(index),
        Expr::Let {
            ty: id(4),
            value: id(5),
            body: id(6),
        },
        Expr::Lam {
            domain: id(0),
            body: id(5),
        },
        Expr::Pi {
            domain: id(0),
            body: id(4),
        },
    ]);
    let decl = Signature {
        name,
        params: vec![],
        ty: id(9),
        body: present.then_some(id(8)),
        inductive: None,
        recursor: None,
    };
    let schema = Schema {
        resolve,
        arena: &arena,
        lookup: |target| (target == name).then_some(&decl),
    };
    assert!(schema.encoder().is_none());
    let empty = Apply("List.nil", &[Zero], &[constant("UInt8")]);
    let binding = Let(&encoder::BYTE_LIST, &empty, &Var(0));
    let exact = byte == NameId(2) && nil == NameId(4);
    assert_eq!(schema.matches(id(7), &binding, &decl), exact && index == 0);
    kani::cover!(exact && index == 0);
    kani::cover!(present && exact);
    kani::cover!(index == 1);
    kani::cover!(!present);
}

#[kani::proof]
fn projection() {
    let checked = prelude();
    let available: bool = kani::any();
    let evidence = available.then_some(&checked);
    let value: Literal = kani::any();
    let owner: NameId = kani::any();
    let index: usize = kani::any();
    let projected = value.project(evidence, owner, index);
    let family = value.family(evidence);
    assert_eq!(family.is_ok(), available);
    if let Literal::Text(id) = value {
        if available {
            assert_eq!(family, Ok(checked.string));
        }
        let permitted = available && owner == checked.string && index == 0;
        assert_eq!(projected.is_ok(), permitted);
        if let Ok(bytes) = projected {
            assert_ne!(bytes, value);
            assert_eq!(bytes, Literal::Utf8(id));
            assert_eq!(bytes.family(evidence), Ok(checked.bytes));
            kani::cover!(id == u32::MAX);
        }
        kani::cover!(!available && owner == checked.string && index == 0);
        kani::cover!(available && owner == checked.string && index == 1);
        kani::cover!(available && owner == checked.bytes && index == 0);
    } else {
        assert!(projected.is_err());
        kani::cover!(available && owner == checked.bytes && index == 0);
    }
}
