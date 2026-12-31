use super::*;
use crate::export::Line;
use serde_json::Value;

const EXPORT: &str = include_str!("../../../tests/fixtures/naturals.ndjson");

fn check_first_zero(input: impl std::io::BufRead, record: usize) -> u32 {
    let mut lines = input.lines();
    let mut next_ie = 0u32;
    for line in lines.by_ref().take(record - 1) {
        let row: Value = serde_json::from_str(&line.unwrap()).unwrap();
        assert!(row.get("natVal").is_none(), "earlier natural literal");
        if let Some(index) = row.get("ie") {
            assert_eq!(index, next_ie);
            next_ie += 1;
        }
    }
    let line = lines.next().expect("missing target record").unwrap();
    let Line::NatVal { ie, digits } = serde_json::from_str(&line).unwrap() else {
        panic!("expected a natural at record {record}");
    };
    assert_eq!(ie, next_ie);
    assert_eq!(digits, "0");
    let zero = Natural::parse(digits.as_bytes()).unwrap();
    assert_eq!(zero, Natural(b"0"));
    assert_eq!(zero.infer(None), Err(Unsupported("unchecked natural type")));
    ie
}

#[test]
fn fixture_first_zero() {
    assert_eq!(check_first_zero(EXPORT.as_bytes(), 53), 36);
}

#[test]
#[ignore = "requires the pinned cb9adefe full Mathlib export on stdin"]
fn mathlib_record_352() {
    let ie = check_first_zero(std::io::stdin().lock(), 352);
    println!("record 352: ie={ie}, natVal=\"0\", canonical=0, unchecked natural type");
}

#[test]
fn exact_decimal_values() {
    for (input, expected) in [("0", "0"), ("000", "0"), ("002", "2"), ("0100", "100")] {
        assert_eq!(
            Natural::parse(input.as_bytes()).unwrap().0,
            expected.as_bytes()
        );
    }
    let huge = "9".repeat(100_000);
    let line = format!(r#"{{"ie":0,"natVal":"{huge}"}}"#);
    let Line::NatVal { mut digits, .. } = serde_json::from_str(&line).unwrap() else {
        panic!("expected a natural");
    };
    assert_eq!(
        Natural::parse(digits.as_bytes()).unwrap().0,
        huge.as_bytes()
    );
    digits.push('x');
    assert!(Natural::parse(digits.as_bytes()).is_err());
    let Line::NatVal { digits, .. } =
        serde_json::from_str(r#"{"natVal":"00\u0032","ie":0}"#).unwrap()
    else {
        panic!("expected a natural");
    };
    assert_eq!(Natural::parse(digits.as_bytes()).unwrap(), Natural(b"2"));
}

#[test]
fn lean_literal_and_constructor_forms() {
    let records: Vec<Value> = EXPORT
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let group = records
        .iter()
        .find_map(|record| record.get("inductive"))
        .unwrap();
    let nat = CheckedNat(NameId(
        serde_json::from_value(group["types"][0]["name"].clone()).unwrap(),
    ));
    let zero = &group["ctors"][0]["name"];
    let succ = &group["ctors"][1]["name"];
    let expression = |index: &Value| {
        records
            .iter()
            .find(|record| record.get("ie") == Some(index))
            .unwrap()
    };
    let definitions: Vec<_> = records
        .iter()
        .filter_map(|record| record.get("def"))
        .collect();
    assert_eq!(definitions.len(), 8);
    let mut literals = Vec::new();
    for def in &definitions[..5] {
        let digits = expression(&def["value"])["natVal"]
            .as_str()
            .unwrap()
            .as_bytes();
        let typed = Natural::parse(digits).unwrap().infer(Some(&nat)).unwrap();
        assert_eq!(expression(&def["type"])["const"]["name"], typed.ty.0);
        literals.push(typed);
    }
    assert_eq!(
        literals[3].value.0,
        b"340282366920938463463374607431768211456"
    );
    assert_eq!(
        literals[4].value.0,
        b"340282366920938463463374607431768211457"
    );
    assert_ne!(literals[3], literals[4]);
    for (expected, def) in definitions[5..].iter().enumerate() {
        let mut term = expression(&def["value"]);
        let mut successors = 0usize;
        while let Some(app) = term.get("app") {
            assert_eq!(&expression(&app["fn"])["const"]["name"], succ);
            assert!(successors < expected);
            successors += 1;
            term = expression(&app["arg"]);
        }
        assert_eq!(&term["const"]["name"], zero);
        let decimal = successors.to_string();
        for (index, literal) in literals.iter().enumerate() {
            assert_eq!(literal.value.0 == decimal.as_bytes(), index == expected);
        }
    }
}
