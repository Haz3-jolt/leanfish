use super::*;

const CHAIN: &str = include_str!("../fixtures/safety.ndjson");

fn check_chain(stream: &str) {
    verdict(stream.split_once("{\"const\"").unwrap().0, "");
    verdict(stream, "");
    let definitions = stream.match_indices(r#""safety":"safe""#);
    assert_eq!(definitions.clone().count(), 2);
    for (start, field) in definitions {
        for tag in ["unsafe", "partial"] {
            let mut changed = stream.to_owned();
            changed.replace_range(start..start + field.len(), &format!(r#""safety":"{tag}""#));
            assert_eq!(
                verdict(&changed, "unsupported"),
                "unsupported: definition safety\n"
            );
        }
    }
}

#[test]
fn safe_dependency_chain() {
    check_chain(CHAIN);
}

#[test]
fn safety_renamed_controls() {
    let mut records: Vec<Value> = CHAIN
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    for record in &mut records {
        if let Some(index) = record.get_mut("in") {
            *index = json!(index.as_u64().unwrap() + 1);
            record["str"]["str"] = json!(format!("item{}", record["in"]));
        }
        for key in ["lam", "forallE", "const", "def", "thm"] {
            if let Some(node) = record.get_mut(key) {
                node["name"] = json!(node["name"].as_u64().unwrap() + 1);
                if node.get("all").is_some() {
                    node["all"] = json!([node["name"]]);
                }
            }
        }
    }
    records.insert(1, json!({"in":1,"str":{"pre":0,"str":"pad"}}));
    check_chain(&append("", &records));
}

#[test]
fn safety_metadata_validation() {
    for field in [
        "",
        r#""safety":"unknown", "#,
        r#""safety":"unsafe","safety":"safe","#,
    ] {
        verdict(
            &CHAIN.replacen(r#""safety":"safe","#, field, 1),
            "malformed",
        );
    }
}

#[test]
fn safety_unresolved_prerequisite() {
    for (stream, reason) in [
        (CHAIN.replacen("[1]", "[1,2]", 1), "mutual declaration"),
        (
            CHAIN.replacen("\"safe\"", "\"partial\"", 1),
            "definition safety",
        ),
        (
            append(primitives(), &[json!({"ie":7,"natVal":"0"})]),
            "unchecked natural type",
        ),
        (
            append(primitives(), &[json!({"ie":7,"strVal":"x"})]),
            "unchecked string prelude",
        ),
    ] {
        assert_eq!(
            verdict(&stream, "unsupported"),
            format!("unsupported: {reason}\n")
        );
    }
}
