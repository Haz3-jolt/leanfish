use crate::export::{Decoder, Record};
use crate::term::Arena;

#[test]
fn identical_checked_graphs() {
    let old = include_str!("../../../tests/fixtures/identity31.ndjson");
    let current = include_str!("../../../tests/fixtures/identity.ndjson");
    for body in [1, 2] {
        let variant = |stream: &str| {
            stream.replace(
                r#""body":1,"name":3"#,
                &format!(r#""body":{body},"name":3"#),
            )
        };
        let old = variant(old);
        let current = variant(current);
        let mut left = Decoder::new(old.as_bytes());
        let mut right = Decoder::new(current.as_bytes());
        let mut first = Arena::default();
        let mut second = Arena::default();
        loop {
            let declarations = crate::Declarations::new();
            let record = left.next_record(&mut first, &declarations).unwrap();
            assert_eq!(
                record,
                right.next_record(&mut second, &declarations).unwrap()
            );
            match record {
                Some(Record::Expr(id)) => assert_eq!(first.get(id), second.get(id)),
                None => break,
                _ => {}
            }
        }
        assert_eq!(left.names, right.names);
        assert!(left.canonical == right.canonical);
    }
}
