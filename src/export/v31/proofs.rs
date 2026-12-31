use crate::CheckError::{Malformed, Unsupported};
use crate::export::Version;
use crate::level::LevelId;
use crate::term::{Arena, Expr};

#[kani::proof]
#[kani::unwind(8)]
fn exact_version() {
    let bytes: [u8; 6] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= bytes.len());
    let version = Version::parse(&bytes[..length]);
    let parameter_count: usize = kani::any();
    let pattern =
        length == 5 && bytes[0] == b'3' && bytes[1] == b'.' && bytes[3] == b'.' && bytes[4] == b'0';
    match version {
        Ok(Version::V31) => assert!(pattern && bytes[2] == b'1'),
        Ok(Version::V32) => assert!(pattern && bytes[2] == b'2'),
        Err(Malformed(_)) => assert!(length == 0),
        Err(Unsupported(_)) => {
            assert!(length != 0 && !(pattern && matches!(bytes[2], b'1' | b'2')))
        }
        _ => unreachable!(),
    }
    if let Ok(profile) = version {
        assert_eq!(
            profile.allows_scoped_products(parameter_count),
            bytes[2] == b'2' || parameter_count == 0
        );
    }
    kani::cover!(version == Ok(Version::V31));
    kani::cover!(version == Ok(Version::V32));
    kani::cover!(length == 6 && matches!(version, Err(Unsupported(_))));
}

#[kani::proof]
#[kani::unwind(6)]
fn polymorphic_values() {
    let mut arena = Arena::default();
    let mut allowed = [false; 4];
    for index in 0..4 {
        let tag: u8 = kani::any();
        let right: u32 = kani::any();
        let expr = match tag {
            0 => Expr::Sort(LevelId::ZERO),
            1 => Expr::BVar(kani::any()),
            _ => {
                let left: u32 = kani::any();
                kani::assume(left < index && right < index);
                let domain = arena.resolve(left).unwrap();
                let body = arena.resolve(right).unwrap();
                match tag {
                    2 => Expr::Lam { domain, body },
                    3 => Expr::Pi { domain, body },
                    _ => Expr::App {
                        function: domain,
                        argument: body,
                    },
                }
            }
        };
        let id = arena.push(index, expr).unwrap();
        allowed[index as usize] = tag < 2 || (tag == 2 && allowed[right as usize]);
        let result = super::simple_value(&arena, id);
        assert_eq!(result, allowed[index as usize]);
        kani::cover!(index == 3 && tag == 2 && result);
        kani::cover!(index == 3 && tag == 2 && !result);
    }
}
