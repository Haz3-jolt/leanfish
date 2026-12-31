use super::*;
use crate::export::{Inductive, Object};
use Argument::{Bound, Compound};
use MotiveScope::{FreshSort, PropOnly};
use Sort::{Param, Positive, Prop};
use serde_json::{Value, json};

const DATA: Binder = Binder {
    sort: Some(Positive),
    recursive: false,
};
const PROOF: Binder = Binder {
    sort: Some(Prop),
    recursive: false,
};
const EMPTY: Constructor<'static> = Constructor {
    telescope: &[],
    result: &[],
};
const BASE: CheckedFamily<'static> = CheckedFamily {
    sort: Some(Prop),
    levels: &[],
    parameters: 0,
    indices: 0,
    constructors: Some(&[]),
};
const FRESH: NameId = NameId(7);

fn singleton<'a>(constructors: &'a [Constructor<'a>]) -> CheckedFamily<'a> {
    CheckedFamily {
        constructors: Some(constructors),
        ..BASE
    }
}

fn motive<'a>(levels: &'a [NameId], sort: Sort, large: bool) -> CheckedRecursorView<'a> {
    CheckedRecursorView {
        levels,
        codomain: Some(sort),
        has_large_elim: large,
    }
}

#[test]
fn singleton_allows_fresh_sort() {
    let constructors = [Constructor {
        telescope: &[DATA, PROOF],
        result: &[Some(Bound(1))],
    }];
    let family = CheckedFamily {
        parameters: 1,
        ..singleton(&constructors)
    };
    assert_eq!(eligibility(&family), Ok(FreshSort));
    assert_eq!(
        check_motive(&family, &motive(&[FRESH], Param(FRESH), true)),
        Ok(())
    );
    assert_eq!(check_motive(&family, &motive(&[], Prop, false)), Ok(()));
    let recursive = Binder {
        recursive: true,
        ..PROOF
    };
    let fields = [recursive];
    assert_eq!(
        eligibility(&singleton(&[Constructor {
            telescope: &fields,
            ..EMPTY
        }])),
        Ok(PropOnly)
    );
}

#[test]
fn hidden_witness_is_prop_only() {
    let constructors = [Constructor {
        telescope: &[DATA, DATA, PROOF],
        result: &[Some(Bound(2))],
    }];
    let family = CheckedFamily {
        parameters: 1,
        ..singleton(&constructors)
    };
    assert_eq!(eligibility(&family), Ok(PropOnly));
    assert_eq!(check_motive(&family, &motive(&[], Prop, false)), Ok(()));
    assert!(matches!(
        check_motive(&family, &motive(&[FRESH], Param(FRESH), true)),
        Err(Invalid(_))
    ));
}

#[test]
fn empty_and_multiple_constructors() {
    assert_eq!(eligibility(&BASE), Ok(FreshSort));
    let alternatives = singleton(&[EMPTY, EMPTY]);
    assert_eq!(eligibility(&alternatives), Ok(PropOnly));
    assert_eq!(
        eligibility(&CheckedFamily {
            sort: Some(Positive),
            ..alternatives
        }),
        Ok(FreshSort)
    );
}

#[test]
fn parameter_and_index_controls() {
    let check = |parameters: usize, telescope: &[Binder], result: &[Option<Argument>]| {
        eligibility(&CheckedFamily {
            parameters,
            indices: result.len() - parameters,
            ..singleton(&[Constructor { telescope, result }])
        })
    };
    let first = Some(Bound(1));
    let last = Some(Bound(0));
    assert_eq!(check(2, &[DATA, DATA], &[first, last]), Ok(FreshSort));
    assert_eq!(check(2, &[DATA, DATA], &[first, last, last]), Ok(FreshSort));
    assert_eq!(check(1, &[DATA, DATA], &[first, last]), Ok(PropOnly));
    assert_eq!(check(0, &[DATA, DATA], &[last, first]), Ok(PropOnly));
    assert_eq!(check(0, &[DATA], &[Some(Compound)]), Ok(PropOnly));
    assert_eq!(check(1, &[DATA, PROOF], &[first, first]), Ok(PropOnly));
    assert!(matches!(check(1, &[DATA, DATA], &[last]), Err(Invalid(_))));
    assert!(matches!(check(0, &[DATA], &[first]), Err(Invalid(_))));
}

#[test]
fn possibly_zero_sort_is_not_positive() {
    let level = NameId(1);
    let family = CheckedFamily {
        sort: Some(Param(level)),
        levels: &[level],
        ..singleton(&[EMPTY, EMPTY])
    };
    assert_eq!(eligibility(&family), Ok(PropOnly));
    assert!(matches!(
        check_motive(&family, &motive(&[FRESH, level], Param(FRESH), true)),
        Err(Invalid(_))
    ));
    let binder = Binder {
        sort: family.sort,
        ..PROOF
    };
    assert_eq!(
        eligibility(&CheckedFamily {
            constructors: Some(&[Constructor {
                telescope: &[binder],
                ..EMPTY
            }]),
            ..family
        }),
        Ok(FreshSort)
    );
}

#[test]
fn recursor_cannot_forge_large_elimination() {
    for flag in [false, true] {
        for levels in [&[][..], &[FRESH]] {
            for sort in [Prop, Param(FRESH), Positive] {
                let recursor = motive(levels, sort, flag);
                let check = check_motive(&singleton(&[EMPTY, EMPTY]), &recursor);
                assert_eq!(check.is_ok(), !flag && levels.is_empty() && sort == Prop);
                let fresh = flag && levels == [FRESH] && sort == Param(FRESH);
                assert_eq!(
                    check_motive(&BASE, &recursor).is_ok(),
                    fresh || check.is_ok()
                );
            }
        }
    }
}

#[test]
fn unresolved_elimination_declines() {
    for family in [
        CheckedFamily { sort: None, ..BASE },
        CheckedFamily {
            constructors: None,
            ..BASE
        },
        singleton(&[
            EMPTY,
            Constructor {
                telescope: &[Binder { sort: None, ..DATA }],
                ..EMPTY
            },
        ]),
        CheckedFamily {
            indices: 1,
            ..singleton(&[Constructor {
                result: &[None],
                ..EMPTY
            }])
        },
    ] {
        assert!(matches!(
            check_motive(&family, &motive(&[], Prop, false)),
            Err(Unsupported(_))
        ));
    }
    let missing = CheckedRecursorView {
        codomain: None,
        ..motive(&[], Prop, false)
    };
    assert!(matches!(check_motive(&BASE, &missing), Err(Unsupported(_))));
}

#[test]
fn renamed_elimination_controls() {
    for (inherited, fresh) in [(NameId(1), FRESH), (NameId(4000), NameId(1))] {
        let family = CheckedFamily {
            levels: &[inherited],
            ..BASE
        };
        assert_eq!(
            check_motive(&family, &motive(&[fresh, inherited], Param(fresh), true)),
            Ok(())
        );
        for prefix in [
            [inherited, inherited],
            [inherited, fresh],
            [NameId(0), inherited],
        ] {
            assert!(matches!(
                check_motive(&family, &motive(&prefix, Param(prefix[0]), true)),
                Err(Invalid(_))
            ));
        }
    }
}

fn projected_check(records: &str, family: &CheckedFamily<'_>) -> Result<(), CheckError> {
    let mut prefix = String::new();
    let mut group = None;
    for line in records.lines() {
        let mut record: Value = serde_json::from_str(line).unwrap();
        if let Some(value) = record.get("inductive") {
            group = Some(serde_json::from_value::<Inductive>(value.clone()).unwrap());
            continue;
        }
        if record.get("const").is_some() {
            record = json!({"ie":record["ie"], "bvar":0});
        }
        prefix.push_str(&record.to_string());
        prefix.push('\n');
    }
    let mut decoder = Decoder::new(prefix.as_bytes());
    let mut arena = Arena::default();
    while decoder.next_record(&mut arena).unwrap().is_some() {}
    let group = group.unwrap();
    group.check_structure(&decoder, &arena).unwrap();
    let Object(owner) = &group.types[0];
    group.recs[0]
        .0
        .check_elimination(&decoder, &arena, owner, family)
}

#[test]
fn structurally_valid_recursors_still_require_semantic_checks() {
    let source = include_str!("../../../../tests/fixtures/inductives.ndjson");
    let family = singleton(&[EMPTY, EMPTY]);
    let unresolved = CheckedFamily {
        sort: None,
        ..family
    };
    assert!(matches!(
        projected_check(source, &unresolved),
        Err(Unsupported("unresolved elimination universe"))
    ));
    assert!(matches!(
        check_motive(&unresolved, &motive(&[], Positive, false)),
        Err(Unsupported("unresolved elimination universe"))
    ));
    let fixed_positive_sort = 0;
    for large in [true, false] {
        for fresh in [true, false] {
            for body in [60, 2, fixed_positive_sort, 61] {
                let mut records = String::new();
                for line in source.lines() {
                    let mut record: Value = serde_json::from_str(line).unwrap();
                    if record["ie"] == 62 {
                        record["forallE"]["body"] = json!(body);
                    }
                    if record["inductive"]["types"][0]["name"] == 17 {
                        record["inductive"]["types"][0]["hasLargeElim"] = json!(large);
                        let rec = &mut record["inductive"]["recs"][0];
                        if fresh {
                            rec["levelParams"] = json!([3]);
                        }
                        if large {
                            rec["rules"] = json!([{"ctor":18,"nfields":0,"rhs":0}, {"ctor":19,"nfields":0,"rhs":0}]);
                        }
                    }
                    records.push_str(&record.to_string());
                    records.push('\n');
                }
                let result = projected_check(&records, &family);
                if body == fixed_positive_sort {
                    assert!(matches!(
                        projected_check(&records, &unresolved),
                        Err(Invalid("expected Prop or fresh motive sort"))
                    ));
                }
                match (large, fresh, body) {
                    (false, false, 60) => result.unwrap(),
                    (_, _, 61) => assert!(matches!(result, Err(Unsupported(_)))),
                    _ => assert!(matches!(result, Err(Invalid(_)))),
                }
            }
        }
    }
}

fn replay(file: &str, family: &CheckedFamily<'_>) -> Result<(), CheckError> {
    let directory = std::path::PathBuf::from(std::env::var_os("PROP_ELIM_DIR").unwrap());
    let input = std::fs::read_to_string(directory.join(format!("{file}.ndjson"))).unwrap();
    projected_check(&input, family)
}

#[test]
#[ignore = "requires frozen streams from scripts/check-prop-elim.sh"]
fn frozen_recursors() {
    let alternatives = singleton(&[EMPTY, EMPTY]);
    replay("072_boolPropRec", &alternatives).unwrap();
    let witness = Binder {
        sort: Some(Param(NameId(2))),
        ..DATA
    };
    replay(
        "074_existsRec",
        &CheckedFamily {
            parameters: 2,
            levels: &[NameId(2)],
            ..singleton(&[Constructor {
                telescope: &[DATA, DATA, witness, PROOF],
                result: &[Some(Bound(3)), Some(Bound(2))],
            }])
        },
    )
    .unwrap();
    replay(
        "076_sortElimPropRec",
        &CheckedFamily {
            parameters: 1,
            indices: 2,
            ..singleton(&[Constructor {
                telescope: &[DATA, DATA, DATA],
                result: &[Some(Bound(2)), Some(Bound(0)), Some(Bound(1))],
            }])
        },
    )
    .unwrap();
    let forbidden = Err(Invalid("inconsistent recursor elimination universe"));
    assert_eq!(
        replay(
            "large-elim-index-occurs",
            &CheckedFamily {
                indices: 1,
                ..singleton(&[Constructor {
                    telescope: &[DATA],
                    result: &[Some(Compound)]
                }])
            }
        ),
        forbidden
    );
    assert_eq!(
        replay(
            "large-elim-param",
            &CheckedFamily {
                sort: Some(Param(NameId(4))),
                levels: &[NameId(4)],
                ..alternatives
            }
        ),
        forbidden
    );
}

#[test]
#[ignore = "requires pinned Lean streams from scripts/check-prop-elim.sh"]
fn regenerated_recursors() {
    for (file, field, valid) in [
        ("SealedProof", PROOF, true),
        ("smaller", PROOF, true),
        ("Secret", DATA, true),
        ("forged", DATA, false),
    ] {
        let fields = [DATA, field];
        let constructors = [Constructor {
            telescope: &fields,
            result: &[Some(Bound(1))],
        }];
        let family = CheckedFamily {
            parameters: 1,
            ..singleton(&constructors)
        };
        let result = replay(file, &family);
        if valid {
            result.unwrap();
        } else {
            assert!(matches!(
                result,
                Err(Invalid("inconsistent recursor elimination universe"))
            ));
        }
    }
}
