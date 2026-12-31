use super::structure::CheckedGroup;
use super::{Arena, Decoder, Expr, ExprId, Inductive, Level, LevelId, NameId, Object};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::term::{Recursor, Signature};
use std::io::BufRead;

mod field;
mod schema;

use field::{Field, Head, classify, de_bruijn};
use schema::{Constructor, Family, Term};

type Name = NameId;

#[derive(Clone, Copy)]
enum Universe {
    Type(Option<NameId>),
    Param(NameId),
}

impl Universe {
    fn matches(self, arena: &Arena, id: LevelId) -> bool {
        match (self, arena.levels.get(id)) {
            (Self::Param(name), Some(Level::Param(actual))) => name == actual,
            (Self::Type(None), Some(Level::Succ(base))) => base == LevelId::ZERO,
            (Self::Type(Some(name)), Some(Level::Succ(base))) => {
                Self::Param(name).matches(arena, base)
            }
            _ => false,
        }
    }
}

fn levels_match(arena: &Arena, expected: &[Universe], actual: &[LevelId]) -> bool {
    expected.len() == actual.len()
        && expected
            .iter()
            .zip(actual)
            .all(|(level, id)| level.matches(arena, *id))
}

impl Term {
    fn matches(&self, arena: &Arena, id: ExprId, depth: usize) -> bool {
        match (self, arena.get(id)) {
            (Self::Sort(level), Expr::Sort(actual)) => level.matches(arena, *actual),
            (Self::Var(slot), Expr::BVar(index)) => de_bruijn(*slot, depth) == Some(*index),
            (
                Self::Const(name, levels),
                Expr::Const {
                    name: actual,
                    levels: args,
                },
            ) => name == actual && levels_match(arena, levels, args),
            (Self::App(head, arg), Expr::App { function, argument }) => {
                head.matches(arena, *function, depth) && arg.matches(arena, *argument, depth)
            }
            (Self::Pi(ty, rest), Expr::Pi { domain, body })
            | (Self::Lam(ty, rest), Expr::Lam { domain, body }) => {
                ty.matches(arena, *domain, depth) && rest.matches(arena, *body, depth + 1)
            }
            _ => false,
        }
    }
}

impl Family {
    fn eliminator(&self, level: Universe) -> (Term, Vec<Term>) {
        use Term::{Const, Var};
        let (ty, prefix) = self.eliminator_type(level);
        let motive = self.parameters.len();
        let major = prefix.len();
        let mut levels = vec![level];
        levels.extend(&self.levels);
        let call = Const(self.rec, levels).apply(0..major);
        let mut rules = Vec::new();
        for (index, ctor) in self.constructors.iter().enumerate() {
            let minor = Var(motive + 1 + index).apply(major..major + ctor.fields.len());
            let rhs = field::fold_recursive(&ctor.fields, major, minor, |rhs, slot| {
                rhs.app(call.clone().app(Var(slot)))
            });
            rules.push(rhs.lam(&self.fields(ctor)).lam(&prefix));
        }
        (ty, rules)
    }

    fn unsupported_field(&self, arena: &Arena, mut id: ExprId) -> CheckError {
        if matches!(arena.get(id), Expr::BVar(_)) {
            return Invalid("nonuniform field");
        }
        for _ in 0..self.parameters.len() {
            let Expr::App { function, argument } = *arena.get(id) else {
                return Unsupported("constructor field type");
            };
            if !matches!(arena.get(argument), Expr::BVar(_)) {
                return Unsupported("nested field");
            }
            id = function;
        }
        match arena.get(id) {
            Expr::Const { name, .. } if *name == self.name => Invalid("nonuniform field"),
            _ => Unsupported("constructor field type"),
        }
    }

    fn constructor(&self, arena: &Arena, ctor: &Signature) -> Result<Constructor, CheckError> {
        let mut root = ctor.ty;
        for parameter in &self.parameters {
            let Expr::Pi { domain, body } = *arena.get(root) else {
                return Err(Invalid("missing constructor parameter"));
            };
            if !parameter.matches(arena, domain, 0) {
                return Err(Invalid("constructor parameter type"));
            }
            root = body;
        }
        let head = |id| match *arena.get(id) {
            Expr::BVar(index) => Head::Variable(index),
            Expr::Const { name, ref levels }
                if name == self.name && levels_match(arena, &self.levels, levels) =>
            {
                Head::Family
            }
            Expr::App { function, argument } => Head::Application(function, argument),
            _ => Head::Other,
        };
        let mut fields = Vec::new();
        while let Expr::Pi { domain, body } = *arena.get(root) {
            if fields.len() == 8 {
                return Err(Unsupported("constructor field bound"));
            }
            let field_type = |id| classify(id, self.parameters.len(), fields.len(), head);
            let Some(field) = field_type(domain) else {
                return Err(match *arena.get(domain) {
                    Expr::Pi { domain, .. } if field_type(domain) == Some(Field::Recursive) => {
                        Invalid("negative recursive occurrence")
                    }
                    _ => self.unsupported_field(arena, domain),
                });
            };
            fields.push(field);
            root = body;
        }
        if classify(root, self.parameters.len(), fields.len(), head) != Some(Field::Recursive) {
            return Err(Invalid("constructor result"));
        }
        Ok(Constructor {
            name: ctor.name,
            fields,
        })
    }
}

impl Inductive {
    pub(super) fn check_recursive(
        mut self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<CheckedGroup, CheckError> {
        let ([Object(owner)], [Object(rec)]) = (&*self.types, &*self.recs) else {
            return Err(Unsupported("inductive semantics"));
        };
        if owner.num_indices != 0
            || owner.num_nested != 0
            || owner.num_params > 2
            || !(2..=8).contains(&self.ctors.len())
            || owner.decl.level_params.len() > 1
            || !owner.is_rec
            || owner.is_unsafe
            || owner.is_impredicative
            || owner.is_k
            || owner.has_eta
            || owner.has_projections
            || !owner.has_large_elim
            || rec.is_unsafe
            || rec.k
        {
            return Err(Unsupported("inductive semantics"));
        }
        let family = decoder.signature(arena, &owner.decl)?;
        let mut recursor = decoder.signature(arena, &rec.decl)?;
        let sort = Term::Sort(Universe::Type(family.params.first().copied()));
        let parameters = vec![sort.clone(); owner.num_params as usize];
        if !sort.pi(&parameters).matches(arena, family.ty, 0) {
            return Err(Unsupported("inductive semantics"));
        }
        let mut schema = Family {
            name: family.name,
            rec: recursor.name,
            universes: family.params.clone(),
            levels: family.params.iter().copied().map(Universe::Param).collect(),
            parameters,
            constructors: Vec::new(),
        };
        self.ctors.sort_unstable_by_key(|Object(ctor)| ctor.cidx);
        let mut constructors = Vec::new();
        for Object(ctor) in &self.ctors {
            if ctor.is_unsafe {
                return Err(Unsupported("unsafe constructor"));
            }
            let member = decoder.signature(arena, &ctor.decl)?;
            schema
                .constructors
                .push(schema.constructor(arena, &member)?);
            constructors.push(member);
        }
        if !schema
            .constructors
            .iter()
            .any(|ctor| ctor.fields.contains(&Field::Recursive))
        {
            return Err(Unsupported("not a direct recursive family"));
        }
        let Some((&target, rest)) = recursor.params.split_first() else {
            return Err(Invalid("missing elimination universe"));
        };
        if rest != schema.universes || schema.universes.contains(&target) {
            return Err(Invalid("recursor universes"));
        }
        let (ty, rules) = schema.eliminator(Universe::Param(target));
        if !ty.matches(arena, recursor.ty, 0) || rules.len() != rec.rules.len() {
            return Err(Invalid("recursive eliminator type or rule count"));
        }
        for ((ctor, expected), Object(rule)) in
            schema.constructors.iter().zip(rules).zip(&rec.rules)
        {
            if decoder.name(rule.ctor)? != ctor.name
                || rule.nfields as usize != ctor.fields.len()
                || !expected.matches(arena, arena.resolve(rule.rhs)?, 0)
            {
                return Err(Invalid("recursive computation rule"));
            }
        }
        recursor.recursor = Some(Recursor::Direct);
        Ok(CheckedGroup::new(family, constructors, recursor))
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn direct_call_operand() {
    let mut arena = Arena::default();
    let index: usize = kani::any();
    let is_variable: bool = kani::any();
    let argument = if is_variable {
        Expr::BVar(index)
    } else {
        Expr::Const {
            name: NameId(2),
            levels: Box::new([]),
        }
    };
    let actual = arena.push(0, argument).unwrap();
    let depth: usize = kani::any();
    let slot: usize = kani::any();
    kani::assume(depth <= 19);
    let accepted = Term::Var(slot).matches(&arena, actual, depth);
    assert_eq!(
        accepted,
        is_variable && index < depth && depth - 1 - index == slot
    );
    kani::cover!(accepted && depth == 19);
    kani::cover!(!accepted && !is_variable);
    kani::cover!(!accepted && is_variable && index == 1 && depth == 4 && slot == 3);
}

#[test]
fn recursive_publication_is_atomic() {
    use crate::{Declarations, check_records, kernel::PrefixCache};
    let export = include_str!("../../tests/fixtures/recursive.ndjson");
    let unary = export.split_once("{\"in\":12,").unwrap().0;
    let run = |input: &str| {
        let mut declarations = Declarations::new();
        let result = check_records(
            &mut Decoder::new(input.as_bytes()),
            &mut PrefixCache::default(),
            &mut declarations,
        );
        (result, declarations)
    };
    let (result, members) = run(unary);
    result.unwrap();
    assert_eq!(members.len(), 4);
    for id in [1, 2, 3] {
        assert_eq!(members[&NameId(id)].recursor, None);
    }
    assert_eq!(members[&NameId(5)].recursor, Some(Recursor::Direct));
    let forged = unary.replace(r#""rhs":35"#, r#""rhs":24"#);
    let (result, members) = run(&forged);
    assert!(matches!(result, Err(Invalid(_))));
    assert!(members.is_empty());
    let (prefix, group) = unary.split_once("{\"inductive\":").unwrap();
    let prior = format!(
        "{prefix}{}\n{}\n{}\n",
        r#"{"in":12,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"ie":36,"sort":0}"#,
        r#"{"def":{"all":[12],"name":12,"type":0,"value":36,"levelParams":[],"safety":"safe","hints":"opaque"}}"#
    );
    let (result, before) = run(&prior);
    result.unwrap();
    assert!(before.contains_key(&NameId(5)));
    let (result, after) = run(&format!("{prior}{{\"inductive\":{group}"));
    assert_eq!(result, Err(Invalid("duplicate declaration name")));
    assert_eq!(after, before);
}
