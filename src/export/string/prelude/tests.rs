use super::*;
use crate::export::Record;
use crate::kernel::{Judgment, check_declaration};
use crate::level::LevelId;
use std::io::Cursor;

#[test]
#[ignore = "requires leanexport Strings -- sampleText on stdin"]
fn checked_string_export() {
    let input = std::io::read_to_string(std::io::stdin().lock()).unwrap();
    let text = r#""strVal":"aé""#;
    assert!(input.contains(text));
    crate::check_export(input.as_bytes()).unwrap();
    let replay = |replacement| crate::check_export(input.replace(text, replacement).as_bytes());
    replay(r#""strVal":"Lean""#).unwrap();
    replay(r#""strVal":"😀\u0000e\u0301""#).unwrap();
    assert_eq!(
        replay(r#""byteArrayVal":"61c3a9""#),
        Err(Unsupported("byte array literal"))
    );
    assert!(matches!(
        replay(r#""strVal":"\ud800""#),
        Err(CheckError::Malformed(_))
    ));
    for component in ["ofBitVec", "ofByteArray", "IsValidUTF8", "utf8Encode"] {
        let forged = input.replace(&format!(r#""str":"{component}""#), r#""str":"impostor""#);
        assert_ne!(input, forged);
        assert_eq!(
            crate::check_export(forged.as_bytes()),
            Err(Unsupported("unchecked string prelude"))
        );
    }
}

#[test]
#[ignore = "requires the unmodified 11260-record Mathlib prefix on stdin"]
fn mathlib_auto_param() {
    let input = std::io::read_to_string(std::io::stdin().lock()).unwrap();
    let record = |position: usize| {
        serde_json::from_str::<serde_json::Value>(input.lines().nth(position - 1).unwrap()).unwrap()
    };
    assert_eq!(record(11210)["strVal"], "Lean");
    let mut decoder = Decoder::new(input.as_bytes());
    let mut declarations = Declarations::new();
    let result = crate::check_records(
        &mut decoder,
        &mut crate::kernel::PrefixCache::default(),
        &mut declarations,
    );
    let (position, line) = decoder.current_record();
    assert_eq!(result, Ok(()), "first stop at {position}: {line}");
    assert_eq!(decoder.decoded, 11260);
    let name = decoder.path("AddMonoid.nsmul_zero._autoParam").unwrap();
    assert_eq!(record(11260)["def"]["name"], name.0);
    assert!(declarations.contains_key(&name));
}

#[derive(Clone, Copy, PartialEq)]
enum Change {
    None,
    MissingBitVec,
    WrongBound,
    WrongWidth,
    OpenWidth,
    WrongSuccessor,
    MissingArray,
    OtherElement,
    OtherEncoder,
    WrongBinder,
    ExtraLevel,
    WrongConstructor,
    Duplicate,
}

struct Fixture {
    decoder: Decoder<Cursor<Vec<u8>>>,
    arena: Arena,
    declarations: Declarations,
    string: NameId,
    ty: ExprId,
    next: u32,
}

impl Fixture {
    fn new(change: Change) -> Self {
        let input = include_str!("../../../../tests/fixtures/recursive.ndjson")
            .replace("Tally", "Nat")
            .replace("start", "zero")
            .replace("tick", "succ");
        let mut decoder = Decoder::new(Cursor::new(input.into_bytes()));
        let mut arena = Arena::default();
        let mut declarations = Declarations::new();
        let mut next = 0;
        while let Some(record) = decoder.next_record(&mut arena, &declarations).unwrap() {
            match record {
                Record::Expr(id) => next = id.index() + 1,
                Record::Structure(group) => {
                    decoder
                        .publish_group(group, &mut arena, &mut declarations)
                        .unwrap();
                    break;
                }
                _ => {}
            }
        }
        let nat = decoder.path("Nat").unwrap();
        let nat_zero = decoder.path("Nat.zero").unwrap();
        let succ = decoder.path("Nat.succ").unwrap();
        let mut name = |parent: NameId, part: &str| {
            let index = decoder.names.len() as u32;
            decoder
                .add_name(index, parent.0, Component::Str(part.into()))
                .unwrap();
            decoder.name(index).unwrap()
        };
        let root = NameId(0);
        let power = name(nat, "pow");
        let lt = name(root, "LT");
        let less = name(lt, "lt");
        let instance = name(root, "instLTNat");
        let fin = name(root, "Fin");
        let fin_mk = name(fin, "mk");
        let fin_rec = name(fin, "rec");
        let bits = name(root, "BitVec");
        let of_fin = name(bits, "ofFin");
        let bits_rec = name(bits, "rec");
        let array = name(root, "Array");
        let byte = name(root, "UInt8");
        let of_bits = name(byte, "ofBitVec");
        let byte_rec = name(byte, "rec");
        let list = name(root, "List");
        let character = name(root, "Char");
        let equality = name(root, "Eq");
        let encode = name(list, "utf8Encode");
        let bytes = name(root, "ByteArray");
        let mk = name(bytes, "mk");
        let bytes_rec = name(bytes, "rec");
        let valid = name(bytes, "IsValidUTF8");
        let intro = name(valid, "intro");
        let valid_rec = name(valid, "rec");
        let string = name(root, "String");
        let of_bytes = name(
            string,
            if change == Change::WrongConstructor {
                "mk"
            } else {
                "ofByteArray"
            },
        );
        let string_rec = name(string, "rec");
        arena.strings = Prelude {
            equality: Some(equality),
            list: Some(list),
            character: Some(character),
            array: (change != Change::MissingArray).then_some(array),
            encode: Some(encode),
            ..arena.strings
        };
        let zero = LevelId::ZERO;
        let one = arena.levels.resolve(1).unwrap();
        let mut add = |expr| {
            let id = arena.push(next, expr).unwrap();
            next += 1;
            id
        };
        let head = |name, levels: &[LevelId]| Expr::Const {
            name,
            levels: levels.into(),
        };
        let app = |function, argument| Expr::App { function, argument };
        let pi = |domain, body| Expr::Pi { domain, body };
        let prop = add(Expr::Sort(zero));
        let universe = add(Expr::Sort(one));
        let first = add(Expr::BVar(0));
        let second = add(Expr::BVar(1));
        let third = add(Expr::BVar(2));
        let nat_ty = add(head(nat, &[]));
        let indexed = add(pi(nat_ty, universe));
        let less = add(head(less, &[zero]));
        let less = add(app(less, nat_ty));
        let instance = add(head(instance, &[]));
        let less = add(app(less, instance));
        let less = add(app(less, first));
        let bound = add(app(less, second));
        let fin_ty = add(head(fin, &[]));
        let fin_result = add(app(fin_ty, third));
        let fin_intro = add(pi(bound, fin_result));
        let fin_intro = add(pi(nat_ty, fin_intro));
        let fin_intro = add(pi(nat_ty, fin_intro));
        let start = add(head(nat_zero, &[]));
        let step = add(head(succ, &[]));
        let one_nat = add(app(step, start));
        let two = add(app(step, one_nat));
        let pow = add(head(power, &[]));
        let pow = add(app(
            pow,
            if change == Change::WrongBound {
                one_nat
            } else {
                two
            },
        ));
        let size = add(app(pow, first));
        let field = add(app(fin_ty, size));
        let bits_ty = add(head(bits, &[]));
        let bits_result = add(app(bits_ty, second));
        let bits_intro = add(pi(field, bits_result));
        let bits_intro = add(pi(nat_ty, bits_intro));
        let width = if change == Change::WrongWidth { 16 } else { 8 };
        let mut index = if change == Change::OpenWidth {
            first
        } else {
            start
        };
        for depth in 0..width {
            let function = if change == Change::WrongSuccessor && depth == 4 {
                pow
            } else {
                step
            };
            index = add(app(function, index));
        }
        let byte_domain = add(app(bits_ty, index));
        let byte_ty = add(head(byte, &[]));
        let byte_intro = add(pi(byte_domain, byte_ty));
        let array_ty = add(head(array, &[zero]));
        let element = add(head(
            if change == Change::OtherElement {
                character
            } else {
                byte
            },
            &[],
        ));
        let data = add(app(array_ty, element));
        let bytes_ty = add(head(bytes, &[]));
        let mk_ty = add(pi(data, bytes_ty));
        let valid_ty = add(pi(bytes_ty, prop));
        let list_ty = add(head(list, &[zero]));
        let char_ty = add(head(character, &[]));
        let chars = add(app(list_ty, char_ty));
        let encoder = add(head(
            if change == Change::OtherEncoder {
                mk
            } else {
                encode
            },
            &[],
        ));
        let encoded = add(app(encoder, first));
        let eq = add(head(equality, &[one]));
        let eq = add(app(eq, bytes_ty));
        let eq = add(app(eq, second));
        let eq = add(app(eq, encoded));
        let predicate = add(head(valid, &[]));
        let result = add(app(predicate, third));
        let intro_ty = add(pi(eq, result));
        let intro_ty = add(pi(chars, intro_ty));
        let intro_ty = add(pi(bytes_ty, intro_ty));
        let proof = add(app(
            predicate,
            if change == Change::WrongBinder {
                second
            } else {
                first
            },
        ));
        let ty = add(head(
            string,
            if change == Change::ExtraLevel {
                std::slice::from_ref(&zero)
            } else {
                &[]
            },
        ));
        let ctor_ty = add(pi(proof, ty));
        let ctor_ty = add(pi(bytes_ty, ctor_ty));
        let signature = |name, ty| Signature {
            name,
            ty,
            params: vec![],
            identity_domain: None,
            recursor: None,
        };
        for (family, family_ty, ctor, domain, rec) in [
            (fin, indexed, fin_mk, fin_intro, fin_rec),
            (bits, indexed, of_fin, bits_intro, bits_rec),
            (byte, universe, of_bits, byte_intro, byte_rec),
            (bytes, universe, mk, mk_ty, bytes_rec),
            (valid, valid_ty, intro, intro_ty, valid_rec),
            (string, universe, of_bytes, ctor_ty, string_rec),
        ] {
            if change == Change::MissingBitVec && family == bits {
                continue;
            }
            let duplicate = change == Change::Duplicate && family == string;
            if duplicate {
                declarations.insert(rec, signature(rec, prop));
            }
            let group = CheckedGroup::new(
                signature(family, family_ty),
                [signature(ctor, domain)],
                signature(rec, prop),
            );
            let result = decoder.publish_group(group, &mut arena, &mut declarations);
            assert_eq!(result.is_err(), duplicate);
        }
        Self {
            decoder,
            arena,
            declarations,
            string,
            ty,
            next,
        }
    }

    fn literal(&mut self, field: &str) -> Result<ExprId, CheckError> {
        self.decoder.input = Cursor::new(format!("{{\"ie\":{},{field}}}", self.next).into_bytes());
        let Some(Record::Expr(id)) = self
            .decoder
            .next_record(&mut self.arena, &self.declarations)?
        else {
            panic!()
        };
        self.next += 1;
        Ok(id)
    }

    fn push(&mut self, expr: Expr) -> ExprId {
        let id = self.arena.push(self.next, expr).unwrap();
        self.next += 1;
        id
    }

    fn check(&self, ty: ExprId, value: ExprId) -> Result<(), CheckError> {
        let definition = Theorem {
            name: NameId(99),
            params: vec![],
            ty,
            value,
        };
        check_declaration(
            &self.arena,
            &definition,
            &self.declarations,
            Judgment::Definition,
            true,
        )
    }
}

#[test]
fn byte_registration_requires_checked_bitvec_eight() {
    let valid = Fixture::new(Change::None);
    assert_eq!(
        valid.arena.strings.byte,
        Some(valid.decoder.path("UInt8").unwrap())
    );
    for change in [
        Change::WrongWidth,
        Change::OpenWidth,
        Change::WrongSuccessor,
        Change::MissingBitVec,
        Change::WrongBound,
    ] {
        let mut other = Fixture::new(change);
        assert_eq!(other.arena.strings.byte, None);
        assert_eq!(other.arena.strings.bytes, None);
        assert_eq!(
            other.literal(r#""strVal":"Lean""#),
            Err(Unsupported("unchecked string prelude"))
        );
    }
}

#[test]
fn authenticated_utf8_inference() {
    let mut fixture = Fixture::new(Change::None);
    for (field, expected) in [
        (r#""strVal":"Lean""#, "Lean"),
        (r#""strVal":"a\u00e9\ud83d\ude00\u0000""#, "aé😀\0"),
        (r#""strVal":"e\u0301""#, "e\u{301}"),
        (r#""strVal":"""#, ""),
    ] {
        let id = fixture.literal(field).unwrap();
        assert_eq!(
            fixture.arena.get(id),
            &Expr::Text(fixture.string, expected.as_bytes().into())
        );
        fixture.check(fixture.ty, id).unwrap();
        assert!(fixture.check(id, id).is_err());
    }
    assert_eq!(
        fixture.literal(r#""byteArrayVal":"4c65616e""#),
        Err(Unsupported("byte array literal"))
    );
    assert!(matches!(
        fixture.literal(r#""strVal":"\ud800""#),
        Err(CheckError::Malformed(_))
    ));
}

#[test]
fn scoped_application_checks_the_string_domain_and_argument() {
    let mut fixture = Fixture::new(Change::None);
    let text = fixture.literal(r#""strVal":"Lean""#).unwrap();
    let body = fixture.push(Expr::BVar(0));
    let function = fixture.push(Expr::Lam {
        domain: fixture.ty,
        body,
    });
    let call = fixture.push(Expr::App {
        function,
        argument: text,
    });
    fixture.check(fixture.ty, call).unwrap();
    let wrong = fixture.push(Expr::App {
        function,
        argument: fixture.ty,
    });
    assert!(matches!(
        fixture.check(fixture.ty, wrong),
        Err(CheckError::Invalid(_))
    ));
    let wrong_type = fixture.push(Expr::Const {
        name: fixture.string,
        levels: Box::new([LevelId::ZERO]),
    });
    assert!(matches!(
        fixture.check(wrong_type, text),
        Err(CheckError::Invalid(_))
    ));
    let bytes = fixture.push(Expr::Const {
        name: fixture.decoder.path("ByteArray").unwrap(),
        levels: Box::new([]),
    });
    assert!(fixture.check(bytes, text).is_err());
    let prop = fixture.push(Expr::Sort(LevelId::ZERO));
    assert_eq!(
        fixture.check(prop, text),
        Err(CheckError::Invalid("product type mismatch"))
    );
}

#[test]
fn checked_publication_is_atomic_and_environment_local() {
    let mut valid = Fixture::new(Change::None);
    let literal = valid.literal(r#""strVal":"Lean""#).unwrap();
    for change in [
        Change::MissingArray,
        Change::OtherElement,
        Change::OtherEncoder,
        Change::WrongBinder,
        Change::ExtraLevel,
        Change::WrongConstructor,
        Change::Duplicate,
    ] {
        let mut other = Fixture::new(change);
        assert_eq!(other.string, valid.string);
        assert_eq!(other.arena.strings.string_type(), None);
        assert_eq!(
            other.literal(r#""strVal":"Lean""#),
            Err(Unsupported("unchecked string prelude"))
        );
        let copied = other.push(valid.arena.get(literal).clone());
        let prop = other.push(Expr::Sort(LevelId::ZERO));
        assert_eq!(
            other.check(prop, copied),
            Err(Unsupported("unchecked string prelude"))
        );
    }
}
