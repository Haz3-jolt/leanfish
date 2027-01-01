use crate::term::{NameId, Signature};

#[derive(Default)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(super) struct Declarations {
    slots: Vec<usize>,
    entries: Vec<Signature>,
}

impl Declarations {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, name: &NameId) -> Option<&Signature> {
        self.entries.get(*self.slots.get(name.0 as usize)?)
    }

    pub fn get_mut(&mut self, name: &NameId) -> Option<&mut Signature> {
        self.entries.get_mut(*self.slots.get(name.0 as usize)?)
    }

    pub fn contains_key(&self, name: &NameId) -> bool {
        self.get(name).is_some()
    }

    pub fn insert(&mut self, name: NameId, signature: Signature) {
        if let Some(entry) = self.get_mut(&name) {
            *entry = signature;
            return;
        }
        let index = name.0 as usize;
        if index >= self.slots.len() {
            self.slots.resize(index + 1, usize::MAX);
        }
        self.slots[index] = self.entries.len();
        self.entries.push(signature);
    }

    pub fn extend(&mut self, entries: impl IntoIterator<Item = (NameId, Signature)>) {
        for (name, signature) in entries {
            self.insert(name, signature);
        }
    }
}

#[cfg(test)]
impl Declarations {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn values(&self) -> std::slice::Iter<'_, Signature> {
        self.entries.iter()
    }

    pub fn from(entries: impl IntoIterator<Item = (NameId, Signature)>) -> Self {
        let mut declarations = Self::new();
        declarations.extend(entries);
        declarations
    }

    pub fn retain(&mut self, keep: impl Fn(&NameId, &Signature) -> bool) {
        for signature in std::mem::take(self).entries {
            if keep(&signature.name, &signature) {
                self.insert(signature.name, signature);
            }
        }
    }
}

#[cfg(test)]
impl std::ops::Index<&NameId> for Declarations {
    type Output = Signature;

    fn index(&self, name: &NameId) -> &Signature {
        self.get(name).unwrap()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CheckError, check_records, export::Decoder, kernel::PrefixCache};
    use std::fmt::Write;

    #[test]
    fn sparse_publication_preserves_names_and_rejects_aliases() {
        let mut input = include_str!("../tests/fixtures/identity.ndjson").to_owned();
        for index in 4..=257 {
            writeln!(
                input,
                r#"{{"in":{index},"str":{{"pre":0,"str":"n{index}"}}}}"#
            )
            .unwrap();
        }
        for name in [257, 4, 129] {
            writeln!(
                input,
                r#"{{"thm":{{"all":[{name}],"levelParams":[],"name":{name},"type":4,"value":6}}}}"#
            )
            .unwrap();
        }
        input.push_str(
            r#"{"in":258,"str":{"pre":0,"str":"n257"}}
{"thm":{"all":[258],"levelParams":[],"name":258,"type":4,"value":6}}"#,
        );
        let mut declarations = Declarations::new();
        let result = check_records(
            &mut Decoder::new(input.as_bytes()),
            &mut PrefixCache::default(),
            &mut declarations,
        );
        assert_eq!(
            result,
            Err(CheckError::Invalid("duplicate declaration name"))
        );
        assert_eq!(declarations.len(), 4);
        for index in 0..=258 {
            let name = NameId(index);
            let present = [1, 4, 129, 257].contains(&index);
            assert_eq!(declarations.contains_key(&name), present);
            assert_eq!(
                declarations.get(&name).map(|sig| sig.name),
                present.then_some(name)
            );
        }
        assert!(!declarations.contains_key(&NameId(u32::MAX)));
    }
}
