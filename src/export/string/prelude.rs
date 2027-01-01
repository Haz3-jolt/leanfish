use super::{CheckedPrelude, Literal};
use crate::CheckError::{self, Unsupported};
use crate::Declarations;
use crate::export::recursive::{
    Term::{self, Const, Sort, Var},
    Universe::{Param, Prop, Type},
};
use crate::export::structure::CheckedGroup;
use crate::export::{Arena, Component, Decoder, Expr, ExprId, NameId, Signature, Theorem};
use std::io::BufRead;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Default)]
pub(crate) struct Prelude {
    equality: Option<NameId>,
    list: Option<NameId>,
    array: Option<NameId>,
    byte: Option<NameId>,
    character: Option<NameId>,
    bytes: Option<NameId>,
    encode: Option<NameId>,
    valid: Option<NameId>,
    checked: Option<CheckedPrelude>,
}

fn constant(name: NameId) -> Term {
    Const(name, vec![])
}

impl Prelude {
    fn authenticate(
        &self,
        arena: &Arena,
        string: NameId,
        constructor: ExprId,
    ) -> Option<CheckedPrelude> {
        let byte_array = self.bytes?;
        let Expr::Pi { domain, body } = *arena.get(constructor) else {
            return None;
        };
        let Expr::Pi {
            domain: proof,
            body: result,
        } = *arena.get(body)
        else {
            return None;
        };
        let Expr::App { function, argument } = *arena.get(proof) else {
            return None;
        };
        let head = |id| match arena.get(id) {
            Expr::Const { name, levels } if levels.is_empty() => Some(*name),
            _ => None,
        };
        (string != byte_array
            && head(domain)? == byte_array
            && head(function)? == self.valid?
            && matches!(arena.get(argument), Expr::BVar(0))
            && head(result)? == string)
            .then_some(CheckedPrelude { string, byte_array })
    }

    pub(crate) fn string_type(&self) -> Option<NameId> {
        self.checked.map(|checked| checked.string)
    }

    pub(in crate::export) fn expression(&self, literal: Literal) -> Result<Expr, CheckError> {
        let typed = literal.infer(self.checked.as_ref())?;
        if Some(typed.ty) != self.string_type() {
            return Err(Unsupported("byte array literal"));
        }
        Ok(Expr::Text(typed.ty, typed.bytes.into_boxed_slice()))
    }
}

impl<R: BufRead> Decoder<R> {
    fn path(&self, path: &str) -> Option<NameId> {
        path.split('.').try_fold(NameId(0), |prefix, part| {
            self.canonical
                .get(&(prefix, Component::Str(part.into())))
                .copied()
        })
    }

    pub(crate) fn publish_group(
        &self,
        group: CheckedGroup,
        arena: &mut Arena,
        declarations: &mut Declarations,
    ) -> Result<(), CheckError> {
        let mut next = arena.strings;
        self.observe_group(arena, &group.0, &mut next);
        group.publish(declarations)?;
        arena.strings = next;
        Ok(())
    }

    fn observe_group(
        &self,
        arena: &Arena,
        members: &[Signature],
        next: &mut Prelude,
    ) -> Option<()> {
        let [family, constructor, rest @ .., _recursor] = members else {
            return None;
        };
        let name = family.name;
        let matches = |path: &str, ctor: &str| {
            self.path(path) == Some(name)
                && self.path(ctor) == Some(constructor.name)
                && family.params == constructor.params
        };
        let shape = |ty: Term, intro: Term| {
            ty.matches(arena, family.ty, 0) && intro.matches(arena, constructor.ty, 0)
        };
        if let [param] = family.params[..] {
            let level = Param(param);
            let universe = Sort(Type(Some(param)));
            let unary = universe.clone().pi(std::slice::from_ref(&universe));
            let applied = Const(name, vec![level]).app(Var(0));
            if matches("List", "List.nil") {
                let [cons] = rest else { return None };
                if self.path("List.cons") == Some(cons.name)
                    && cons.params == family.params
                    && shape(unary, applied.clone().pi(std::slice::from_ref(&universe)))
                    && applied
                        .clone()
                        .pi(&[universe, Var(0), applied])
                        .matches(arena, cons.ty, 0)
                {
                    next.list = Some(name);
                }
            } else if rest.is_empty() && matches("Array", "Array.mk") {
                let list = Const(next.list?, vec![level]).app(Var(0));
                if shape(unary, applied.pi(&[universe, list])) {
                    next.array = Some(name);
                }
            } else if rest.is_empty() && matches("Eq", "Eq.refl") {
                let sort = Sort(level);
                if shape(
                    Sort(Prop).pi(&[sort.clone(), Var(0), Var(0)]),
                    applied.app(Var(1)).app(Var(1)).pi(&[sort, Var(0)]),
                ) {
                    next.equality = Some(name);
                }
            }
            return Some(());
        }
        if !rest.is_empty() || !family.params.is_empty() {
            return None;
        }
        let ty = Sort(Type(None));
        let result = constant(name);
        if matches("UInt8", "UInt8.ofBitVec") {
            let Expr::Pi { domain, body } = *arena.get(constructor.ty) else {
                return None;
            };
            let Expr::App { function, .. } = *arena.get(domain) else {
                return None;
            };
            if ty.matches(arena, family.ty, 0)
                && constant(self.path("BitVec")?).matches(arena, function, 0)
                && result.matches(arena, body, 1)
            {
                next.byte = Some(name);
            }
        } else if matches("Char", "Char.mk") {
            let word = constant(self.path("UInt32")?);
            let valid = constant(self.path("UInt32.IsValidChar")?).app(Var(0));
            if shape(ty, result.pi(&[word, valid])) {
                next.character = Some(name);
            }
        } else if matches("ByteArray", "ByteArray.mk") {
            let array = Const(next.array?, vec![Prop]).app(constant(next.byte?));
            if shape(ty, result.pi(&[array])) {
                next.bytes = Some(name);
            }
        } else if matches("ByteArray.IsValidUTF8", "ByteArray.IsValidUTF8.intro") {
            let bytes = constant(next.bytes?);
            let chars = Const(next.list?, vec![Prop]).app(constant(next.character?));
            let equation = Const(next.equality?, vec![Type(None)])
                .app(bytes.clone())
                .app(Var(0))
                .app(constant(next.encode?).app(Var(1)));
            if shape(
                Sort(Prop).pi(std::slice::from_ref(&bytes)),
                result.app(Var(0)).pi(&[bytes, chars, equation]),
            ) {
                next.valid = Some(name);
            }
        } else if matches("String", "String.ofByteArray") && ty.matches(arena, family.ty, 0) {
            next.checked = next.authenticate(arena, name, constructor.ty);
        }
        Some(())
    }

    pub(crate) fn observe_encoding(
        &self,
        arena: &mut Arena,
        definition: &Theorem,
        declarations: &Declarations,
    ) -> Option<()> {
        if !definition.params.is_empty() || self.path("List.utf8Encode")? != definition.name {
            return None;
        }
        let prelude = arena.strings;
        let character = constant(prelude.character?);
        let byte = constant(prelude.byte?);
        let list = Const(prelude.list?, vec![Prop]);
        let chars = list.clone().app(character.clone());
        let encode = declarations.get(&self.path("String.utf8EncodeChar")?)?;
        let encode_ty = list.app(byte.clone()).pi(std::slice::from_ref(&character));
        let data = Const(self.path("List.flatMap")?, vec![Prop, Prop])
            .app(character)
            .app(byte.clone())
            .app(constant(encode.name))
            .app(Var(0));
        let array = Const(self.path("Array.mk")?, vec![Prop])
            .app(byte)
            .app(data);
        let body = constant(self.path("ByteArray.mk")?).app(array);
        if encode.params.is_empty()
            && encode_ty.matches(arena, encode.ty, 0)
            && constant(prelude.bytes?)
                .pi(std::slice::from_ref(&chars))
                .matches(arena, definition.ty, 0)
            && body.lam(&[chars]).matches(arena, definition.value, 0)
        {
            arena.strings.encode = Some(definition.name);
        }
        Some(())
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn string_constructor() {
    use crate::term::model_expr_id as id;
    let name = || NameId(kani::any());
    let string = name();
    let bytes = name();
    let valid = name();
    let domain = name();
    let predicate = name();
    let result = name();
    let binder = kani::any();
    let head = |name| Expr::Const {
        name,
        levels: Box::new([]),
    };
    let arena = Arena::model(vec![
        head(domain),
        head(predicate),
        Expr::BVar(binder),
        Expr::App {
            function: id(1),
            argument: id(2),
        },
        head(result),
        Expr::Pi {
            domain: id(3),
            body: id(4),
        },
        Expr::Pi {
            domain: id(0),
            body: id(5),
        },
    ]);
    let available: bool = kani::any();
    let prelude = Prelude {
        bytes: Some(bytes),
        valid: available.then_some(valid),
        ..Default::default()
    };
    let checked = prelude.authenticate(&arena, string, id(6));
    let exact = bytes == domain && valid == predicate && result == string && binder == 0;
    assert_eq!(checked.is_some(), available && exact && string != bytes);
    kani::cover!(checked.is_some());
    kani::cover!(available && exact && string == bytes);
    kani::cover!(exact && !available);
    if let Some(checked) = checked {
        assert_eq!(checked.string, string);
        assert_eq!(checked.byte_array, bytes);
    }
}
