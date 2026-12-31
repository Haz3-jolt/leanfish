use super::equation::{Argument, CheckedBranch, Shape, SuppliedRule, TermView, check_rule};
use super::field::{Field, Head, classify, de_bruijn, fold_recursive};
use super::input::{Node, Tables, array, index, keys};
use super::{Invalid, Result, Unsupported};
use Term::{Const, Sort, Var};
use serde_json::{Value, json};
use std::collections::HashSet;

#[derive(Clone)]
pub enum Term {
    Sort(usize),
    Var(usize),
    Const(usize, Vec<usize>),
    App(Box<Term>, Box<Term>),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Term>, Box<Term>),
}

impl TermView for Tables {
    type Domain = Term;

    fn shape(&self, id: usize) -> Result<Shape<'_>> {
        Ok(match &self.nodes[id] {
            Node::Var(index) => Shape::Var(*index),
            Node::Const(name, levels) => Shape::Const(*name, levels),
            Node::App(function, arg) => Shape::App(*function, *arg),
            Node::Lam(ty, body) => Shape::Lam(*ty, *body),
            Node::Sort(_) | Node::Pi(..) => Shape::Other,
        })
    }

    fn domain(&self, expected: &Term, id: usize, depth: usize) -> Result<bool> {
        Ok(expected.matches(&self.nodes, id, depth))
    }
}

impl SuppliedRule {
    pub(crate) fn resolve(tables: &Tables, rule: &Value) -> Result<Self> {
        Ok(Self {
            constructor: tables.name(&rule["ctor"])?,
            nfields: index(&rule["nfields"])?,
            rhs: tables.expr(&rule["rhs"])?,
        })
    }
}

impl Term {
    pub(crate) fn app(self, arg: Self) -> Self {
        Self::App(Box::new(self), Box::new(arg))
    }

    fn apply(self, slots: std::ops::Range<usize>) -> Self {
        slots.fold(self, |term, slot| term.app(Var(slot)))
    }

    pub(crate) fn pi(self, domains: &[Self]) -> Self {
        domains.iter().rev().fold(self, |body, domain| {
            Self::Pi(Box::new(domain.clone()), Box::new(body))
        })
    }

    fn lam(self, domains: &[Self]) -> Self {
        domains.iter().rev().fold(self, |body, domain| {
            Self::Lam(Box::new(domain.clone()), Box::new(body))
        })
    }

    pub(crate) fn matches(&self, nodes: &[Node], id: usize, depth: usize) -> bool {
        match (self, &nodes[id]) {
            (Sort(level), Node::Sort(actual)) => level == actual,
            (Var(slot), Node::Var(index)) => de_bruijn(*slot, depth) == Some(*index),
            (Const(name, levels), Node::Const(actual, args)) => name == actual && levels == args,
            (Self::App(function, arg), Node::App(head, value)) => {
                function.matches(nodes, *head, depth) && arg.matches(nodes, *value, depth)
            }
            (Self::Pi(domain, body), Node::Pi(ty, rest))
            | (Self::Lam(domain, body), Node::Lam(ty, rest)) => {
                domain.matches(nodes, *ty, depth) && body.matches(nodes, *rest, depth + 1)
            }
            _ => false,
        }
    }

    fn check(self, tables: &Tables, value: &Value, reason: &'static str) -> Result<()> {
        if self.matches(&tables.nodes, tables.expr(value)?, 0) {
            Ok(())
        } else {
            Err(Invalid(reason))
        }
    }
}

struct Constructor {
    name: usize,
    fields: Vec<Field>,
}

pub struct Family {
    name: usize,
    rec: usize,
    universes: Vec<usize>,
    levels: Vec<usize>,
    parameters: Vec<Term>,
    constructors: Vec<Constructor>,
}

impl Family {
    pub fn names(&self) -> impl Iterator<Item = usize> {
        [self.name, self.rec]
            .into_iter()
            .chain(self.constructors.iter().map(|ctor| ctor.name))
    }

    fn applied(&self, name: usize) -> Term {
        Const(name, self.levels.clone()).apply(0..self.parameters.len())
    }

    fn fields(&self, ctor: &Constructor) -> Vec<Term> {
        ctor.fields
            .iter()
            .map(|field| match *field {
                Field::Recursive => self.applied(self.name),
                Field::Parameter(slot) => Var(slot),
            })
            .collect()
    }

    fn constructor(&self, tables: &Tables, name: usize, value: &Value) -> Result<Constructor> {
        let mut root = tables.expr(value)?;
        for domain in &self.parameters {
            let Node::Pi(ty, body) = tables.nodes[root] else {
                return Err(Invalid("missing constructor parameter"));
            };
            if !domain.matches(&tables.nodes, ty, 0) {
                return Err(Invalid("constructor parameter type"));
            }
            root = body;
        }
        let head = |id: usize| match &tables.nodes[id] {
            Node::Var(index) => Head::Variable(*index),
            Node::Const(owner, us) if *owner == self.name && *us == self.levels => Head::Family,
            Node::App(function, arg) => Head::Application(*function, *arg),
            _ => Head::Other,
        };
        let mut fields = Vec::new();
        while let Node::Pi(ty, body) = tables.nodes[root] {
            if fields.len() == 8 {
                return Err(Unsupported("constructor field bound"));
            }
            let classify_type = |id| classify(id, self.parameters.len(), fields.len(), head);
            let Some(field) = classify_type(ty) else {
                if let Node::Pi(domain, _) = tables.nodes[ty]
                    && classify_type(domain) == Some(Field::Recursive)
                {
                    return Err(Invalid("negative recursive occurrence"));
                }
                if let Node::App(_, argument) = tables.nodes[ty]
                    && !matches!(tables.nodes[argument], Node::Var(_))
                {
                    return Err(Unsupported("nested field"));
                }
                return Err(match tables.nodes[ty] {
                    Node::App(..) | Node::Var(_) => Invalid("nonuniform field"),
                    _ => Unsupported("field type"),
                });
            };
            fields.push(field);
            root = body;
        }
        if classify(root, self.parameters.len(), fields.len(), head) != Some(Field::Recursive) {
            return Err(Invalid("constructor result"));
        }
        Ok(Constructor { name, fields })
    }

    fn check_eliminator(&self, tables: &Tables, rec: &Value) -> Result<()> {
        let rec_params = array(&rec["levelParams"])?;
        let Some(first) = rec_params.first() else {
            return Err(Invalid("missing elimination level"));
        };
        let fresh = tables.name(first)?;
        if self.universes.contains(&fresh) {
            return Err(Invalid("elimination universe not fresh"));
        }
        let level = tables.level(json!({"param":fresh}))?;
        let mut prefix = self.parameters.clone();
        let motive = prefix.len();
        prefix.push(Sort(level).pi(&[self.applied(self.name)]));
        for ctor in &self.constructors {
            let start = prefix.len();
            let minor =
                fold_recursive(&ctor.fields, start, self.fields(ctor), |mut minor, slot| {
                    minor.push(Var(motive).app(Var(slot)));
                    minor
                });
            let constructed = self
                .applied(ctor.name)
                .apply(start..start + ctor.fields.len());
            prefix.push(Var(motive).app(constructed).pi(&minor));
        }
        let major = prefix.len();
        Var(motive)
            .app(Var(major))
            .pi(&[self.applied(self.name)])
            .pi(&prefix)
            .check(tables, &rec["type"], "eliminator type")?;
        let mut levels = vec![level];
        levels.extend(&self.levels);
        let mut rules = Vec::new();
        for (position, ctor) in self.constructors.iter().enumerate() {
            let fields: Vec<_> = self
                .fields(ctor)
                .into_iter()
                .zip(ctor.fields.iter().map(|field| match field {
                    Field::Parameter(_) => Argument::Plain,
                    Field::Recursive => Argument::Direct {
                        recursor: self.rec,
                        levels: &levels,
                    },
                }))
                .collect();
            let branch = CheckedBranch {
                constructor: ctor.name,
                prefix: &prefix,
                minor: motive + 1 + position,
                fields: &fields,
            };
            let rule = &rec["rules"][position];
            check_rule(tables, &branch, SuppliedRule::resolve(tables, rule)?)?;
            rules.push(json!({"ctor":ctor.name,"nfields":ctor.fields.len(),"rhs":rule["rhs"]}));
        }
        let mut expected_params = vec![fresh];
        expected_params.extend(&self.universes);
        let expected = json!({
            "name": self.rec, "all": [self.name], "levelParams": expected_params,
            "numParams": motive, "numIndices": 0, "numMotives": 1, "numMinors": self.constructors.len(),
            "isUnsafe": false, "k": false, "rules": rules, "type": rec["type"]
        });
        if *rec != expected {
            return Err(Invalid("recursor metadata"));
        }
        Ok(())
    }

    pub fn fold(&self, tables: &Tables, def: &Value) -> Result<usize> {
        let name = tables.name(&def["name"])?;
        let result_param = tables.name(&def["levelParams"][self.universes.len()])?;
        let mut params = self.universes.clone();
        params.push(result_param);
        let expected = json!({
            "name": name, "levelParams": params, "type": def["type"], "value": def["value"],
            "safety": "safe", "all": [name], "hints": def["hints"]
        });
        if self.universes.contains(&result_param) || *def != expected {
            return Err(Invalid("fold metadata"));
        }
        keys(&def["hints"], 1)?;
        index(&def["hints"]["regular"])?;
        let level = tables.level(json!({"param":result_param}))?;
        let result_sort = tables.level(json!({"succ":level}))?;
        let mut domains = self.parameters.clone();
        let result = domains.len();
        domains.push(Sort(result_sort));
        for ctor in &self.constructors {
            let args: Vec<_> = ctor
                .fields
                .iter()
                .map(|field| match *field {
                    Field::Recursive => Var(result),
                    Field::Parameter(slot) => Var(slot),
                })
                .collect();
            domains.push(Var(result).pi(&args));
        }
        let major = domains.len();
        domains.push(self.applied(self.name));
        Var(result)
            .pi(&domains)
            .check(tables, &def["type"], "fold type")?;
        let mut levels = vec![result_sort];
        levels.extend(&self.levels);
        let mut body = Const(self.rec, levels)
            .apply(0..result)
            .app(Var(result).lam(&[self.applied(self.name)]));
        for (index, ctor) in self.constructors.iter().enumerate() {
            let mut minor = Var(result + 1 + index);
            let mut binders = self.fields(ctor);
            for (offset, field) in ctor.fields.iter().enumerate() {
                let slot = if *field == Field::Recursive {
                    binders.push(Var(result));
                    binders.len() - 1
                } else {
                    offset
                };
                minor = minor.app(Var(domains.len() + slot));
            }
            body = body.app(minor.lam(&binders));
        }
        body.app(Var(major))
            .lam(&domains)
            .check(tables, &def["value"], "fold body")?;
        Ok(name)
    }
}

pub fn group(tables: &Tables, group: &Value) -> Result<Family> {
    keys(group, 3)?;
    let [ty] = array(&group["types"])? else {
        return Err(Unsupported("mutual inductive"));
    };
    if ty["numIndices"] != 0 || ty["numNested"] != 0 {
        return Err(Unsupported("indexed or nested inductive"));
    }
    let name = tables.name(&ty["name"])?;
    let rec = tables.recursor(name)?;
    let (universes, levels) = match array(&ty["levelParams"])? {
        [] => (vec![], vec![]),
        [param] => {
            let universe = tables.name(param)?;
            (
                vec![universe],
                vec![tables.level(json!({"param":universe}))?],
            )
        }
        _ => return Err(Unsupported("family universes")),
    };
    let sort = tables.level(json!({"succ":levels.first().copied().unwrap_or(0)}))?;
    let mut root = tables.expr(&ty["type"])?;
    let mut parameters = Vec::new();
    while let Node::Pi(domain, body) = tables.nodes[root] {
        if parameters.len() == 2 || !Sort(sort).matches(&tables.nodes, domain, 0) {
            return Err(Unsupported("parameter telescope"));
        }
        parameters.push(Sort(sort));
        root = body;
    }
    if !Sort(sort).matches(&tables.nodes, root, 0) {
        return Err(Unsupported("family sort"));
    }
    let count = parameters.len();
    let mut family = Family {
        name,
        rec,
        universes,
        levels,
        parameters,
        constructors: Vec::new(),
    };
    let ctors = array(&group["ctors"])?;
    if ctors.len() > 8 {
        return Err(Unsupported("constructor bound"));
    }
    let mut members = HashSet::from([name, rec]);
    let mut ordered = Vec::new();
    for (position, ctor) in ctors.iter().enumerate() {
        let id = tables.name(&ctor["name"])?;
        if !members.insert(id) {
            return Err(Invalid("duplicate constructor"));
        }
        let checked = family.constructor(tables, id, &ctor["type"])?;
        let expected = json!({
            "name": id, "levelParams": family.universes, "type": ctor["type"], "isUnsafe": false,
            "induct": name, "cidx": position, "numParams": count, "numFields": checked.fields.len()
        });
        if *ctor != expected {
            return Err(Invalid("constructor metadata"));
        }
        ordered.push(id);
        family.constructors.push(checked);
    }
    if ctors.len() < 2
        || !family
            .constructors
            .iter()
            .any(|ctor| ctor.fields.contains(&Field::Recursive))
    {
        return Err(Unsupported("not a recursive sum"));
    }
    let expected = json!({
        "name": name, "all": [name], "ctors": ordered, "levelParams": family.universes,
        "type": ty["type"], "numParams": count, "numIndices": 0, "numNested": 0,
        "hasEta": false, "hasLargeElim": true, "hasProjections": false, "isImpredicative": false,
        "isK": false, "isRec": true, "isUnsafe": false
    });
    if *ty != expected {
        return Err(Invalid("family metadata"));
    }
    let [eliminator] = array(&group["recs"])? else {
        return Err(Invalid("recursor count"));
    };
    family.check_eliminator(tables, eliminator)?;
    Ok(family)
}
