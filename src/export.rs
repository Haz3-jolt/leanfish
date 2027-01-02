use crate::CheckError::{self, Malformed, Unsupported};
use crate::level::{Level, LevelId};
use crate::term::{Arena, Expr, ExprId, NameId, Signature, Theorem};
use serde::Deserialize;
use serde::de::{
    Deserializer, Error, IgnoredAny, MapAccess, Visitor, value::MapAccessDeserializer,
};
use std::borrow::Cow;
use std::collections::HashMap;
use std::io::BufRead;
use std::sync::Arc;

mod indexed;
mod inductive;
#[cfg(any(test, kani))]
mod projection;
mod recursive;
mod structure;
mod v31;

pub(crate) use structure::CheckedNat;

#[cfg(kani)]
pub(crate) use inductive::motive_target;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Version {
    V31,
    V32,
}

impl Version {
    fn allows_scoped_products(self, parameter_count: usize) -> bool {
        match self {
            Self::V31 => parameter_count == 0,
            Self::V32 => true,
        }
    }

    fn parse(bytes: &[u8]) -> Result<Self, CheckError> {
        match bytes {
            b"3.1.0" => Ok(Self::V31),
            b"3.2.0" => Ok(Self::V32),
            b"" => Err(Malformed("invalid metadata header")),
            _ => Err(Unsupported("export format version")),
        }
    }
}

struct Object<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
    fn deserialize<D: Deserializer<'de>>(input: D) -> Result<Self, D::Error> {
        struct OnlyMap<T>(std::marker::PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for OnlyMap<T> {
            type Value = Object<T>;

            fn expecting(&self, fmt: &mut std::fmt::Formatter) -> std::fmt::Result {
                fmt.write_str("an object, not a positional array")
            }

            fn visit_map<M: MapAccess<'de>>(self, map: M) -> Result<Self::Value, M::Error> {
                T::deserialize(MapAccessDeserializer::new(map)).map(Object)
            }
        }
        input.deserialize_map(OnlyMap(std::marker::PhantomData))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Metadata {
    format: Object<Format>,
    #[serde(rename = "lean")]
    _lean: Object<Lean>,
    #[serde(rename = "exporter")]
    _exporter: Object<Exporter>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Format {
    version: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lean {
    #[serde(rename = "version")]
    _version: String,
    #[serde(rename = "githash")]
    _githash: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exporter {
    #[serde(rename = "name")]
    _name: String,
    #[serde(rename = "version")]
    _version: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StrName {
    pre: u32,
    str: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NumName {
    pre: u32,
    #[serde(rename = "i")]
    number: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Binder {
    name: u32,
    r#type: u32,
    body: u32,
    binder_info: Cow<'static, str>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Thm {
    name: u32,
    level_params: Vec<u32>,
    r#type: u32,
    value: u32,
    all: Vec<u32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Axiom {
    name: u32,
    level_params: Vec<u32>,
    r#type: u32,
    #[serde(rename = "isUnsafe")]
    _is_unsafe: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct App {
    r#fn: u32,
    arg: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Constant {
    name: u32,
    us: Vec<u32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Let {
    name: u32,
    r#type: u32,
    value: u32,
    body: u32,
    #[serde(rename = "nondep")]
    _nondep: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Projection {
    type_name: u32,
    idx: u32,
    r#struct: u32,
}

#[derive(Deserialize)]
struct MetadataExpr {
    expr: u32,
    #[serde(flatten)]
    _extra: IgnoredAny,
}

enum OtherExpr {
    LetE(Object<Let>),
    Proj(Object<Projection>),
    Mdata(Object<MetadataExpr>),
    Literal,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct DeclRefs {
    name: u32,
    level_params: Vec<u32>,
    r#type: u32,
}

impl DeclRefs {
    fn signature(
        &self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<Signature, CheckError> {
        Ok(Signature {
            name: decoder.name(self.name)?,
            params: self
                .level_params
                .iter()
                .map(|&id| decoder.name(id))
                .collect::<Result<_, _>>()?,
            ty: arena.resolve(self.r#type)?,
            inductive: None,
            body: None,
            recursor: None,
        })
    }
}

#[derive(Deserialize)]
struct Quot {
    #[serde(flatten)]
    decl: DeclRefs,
    #[serde(flatten)]
    _extra: IgnoredAny,
}

#[derive(Deserialize)]
struct Opaque {
    #[serde(flatten)]
    decl: DeclRefs,
    value: u32,
    all: Vec<u32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Regular {
    #[serde(rename = "regular")]
    _height: u32,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Hints {
    Tag(String),
    Regular(Object<Regular>),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Definition {
    name: u32,
    level_params: Vec<u32>,
    r#type: u32,
    value: u32,
    all: Vec<u32>,
    safety: String,
    hints: Hints,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inductive {
    types: Vec<Object<InductiveType>>,
    ctors: Vec<Object<Constructor>>,
    recs: Vec<Object<Recursor>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct InductiveType {
    is_unsafe: bool,
    is_rec: bool,
    is_impredicative: bool,
    is_k: bool,
    has_eta: bool,
    has_projections: bool,
    #[serde(flatten)]
    decl: DeclRefs,
    all: Vec<u32>,
    ctors: Vec<u32>,
    num_params: u32,
    num_indices: u32,
    num_nested: u32,
    has_large_elim: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Constructor {
    is_unsafe: bool,
    #[serde(flatten)]
    decl: DeclRefs,
    induct: u32,
    cidx: u32,
    num_params: u32,
    num_fields: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Recursor {
    is_unsafe: bool,
    k: bool,
    #[serde(flatten)]
    decl: DeclRefs,
    all: Vec<u32>,
    rules: Vec<Object<RecursorRule>>,
    num_params: u32,
    num_indices: u32,
    num_motives: u32,
    num_minors: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RecursorRule {
    ctor: u32,
    nfields: u32,
    rhs: u32,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum Field {
    In(u32),
    Ie(u32),
    Il(u32),
    Meta(Object<Metadata>),
    Str(Object<StrName>),
    Num(Object<NumName>),
    Sort(u32),
    Bvar(u32),
    ForallE(Object<Binder>),
    Lam(Object<Binder>),
    App(Object<App>),
    Thm(Object<Thm>),
    Axiom(Object<Axiom>),
    Succ(u32),
    Max([u32; 2]),
    Imax([u32; 2]),
    Param(u32),
    Const(Object<Constant>),
    LetE(Object<Let>),
    Proj(Object<Projection>),
    Mdata(Object<MetadataExpr>),
    NatVal(String),
    #[serde(rename = "strVal", alias = "byteArrayVal")]
    Literal(serde_json::Value),
    Def(Object<Definition>),
    Opaque(Object<Opaque>),
    Quot(Object<Quot>),
    Inductive(Object<Inductive>),
}

enum Line {
    Header { meta: Object<Metadata> },
    Str { r#in: u32, str: Object<StrName> },
    Num { r#in: u32, num: Object<NumName> },
    Sort { ie: u32, sort: u32 },
    BVar { ie: u32, bvar: u32 },
    Pi { ie: u32, forall_e: Object<Binder> },
    Lam { ie: u32, lam: Object<Binder> },
    App { ie: u32, app: Object<App> },
    Const { ie: u32, constant: Object<Constant> },
    NatVal { ie: u32, digits: String },
    Theorem { thm: Object<Thm> },
    Axiom { axiom: Object<Axiom> },
    Succ { il: u32, succ: u32 },
    Max { il: u32, max: [u32; 2] },
    Imax { il: u32, imax: [u32; 2] },
    Param { il: u32, param: u32 },
    OtherExpr { ie: u32, expr: OtherExpr },
    Definition { def: Object<Definition> },
    Opaque { opaque: Object<Opaque> },
    Quot { quot: Object<Quot> },
    Inductive { inductive: Object<Inductive> },
}

impl<'de> Deserialize<'de> for Line {
    fn deserialize<D: Deserializer<'de>>(input: D) -> Result<Self, D::Error> {
        struct RecordVisitor;

        impl<'de> Visitor<'de> for RecordVisitor {
            type Value = Line;

            fn expecting(&self, fmt: &mut std::fmt::Formatter) -> std::fmt::Result {
                fmt.write_str("an export record")
            }

            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Line, M::Error> {
                let first = Field::deserialize(MapAccessDeserializer::new(&mut map))?;
                let line = match first {
                    Field::Meta(meta) => Line::Header { meta },
                    Field::Thm(thm) => Line::Theorem { thm },
                    Field::Axiom(axiom) => Line::Axiom { axiom },
                    Field::Def(def) => Line::Definition { def },
                    Field::Opaque(opaque) => Line::Opaque { opaque },
                    Field::Quot(quot) => Line::Quot { quot },
                    Field::Inductive(inductive) => Line::Inductive { inductive },
                    _ => {
                        let second = Field::deserialize(MapAccessDeserializer::new(&mut map))?;
                        Line::indexed(first, second)
                            .ok_or_else(|| M::Error::custom("invalid index"))?
                    }
                };
                if map.next_key::<IgnoredAny>()?.is_some() {
                    return Err(M::Error::custom("extra record field"));
                }
                Ok(line)
            }
        }

        input.deserialize_map(RecordVisitor)
    }
}

impl Line {
    fn canonical_binder(mut input: &str) -> Option<Self> {
        fn separate(input: &mut &str, separator: char) -> Option<()> {
            let rest = input.strip_prefix(separator)?;
            *input = rest.strip_prefix(' ').unwrap_or(rest);
            Some(())
        }

        fn field(input: &mut &str, token: &str) -> bool {
            let Some(value) = input.strip_prefix(token) else {
                return false;
            };
            *input = value.strip_prefix(' ').unwrap_or(value);
            true
        }

        fn index(input: &mut &str) -> Option<u32> {
            let bytes = input.as_bytes();
            if bytes.first() == Some(&b'0') && bytes.get(1).is_some_and(u8::is_ascii_digit) {
                return None;
            }
            let mut value = 0u64;
            for (offset, byte) in input.bytes().take(11).enumerate() {
                if !byte.is_ascii_digit() {
                    if offset == 0 {
                        return None;
                    }
                    *input = &input[offset..];
                    return u32::try_from(value).ok();
                }
                value = value * 10 + u64::from(byte - b'0');
            }
            None
        }

        fn binder(input: &mut &str) -> Option<Object<Binder>> {
            let (mut name, mut ty, mut body, mut info) = (None, None, None, None);
            for separator in ['{', ',', ',', ','] {
                separate(input, separator)?;
                if field(input, r#""name":"#) {
                    name = Some(index(input)?);
                } else if field(input, r#""type":"#) {
                    ty = Some(index(input)?);
                } else if field(input, r#""body":"#) {
                    body = Some(index(input)?);
                } else if field(input, r#""binderInfo":"#) {
                    *input = input.strip_prefix(r#""default""#)?;
                    info = Some(Cow::Borrowed("default"));
                } else {
                    return None;
                }
            }
            *input = input.strip_prefix('}')?;
            Some(Object(Binder {
                name: name?,
                r#type: ty?,
                body: body?,
                binder_info: info?,
            }))
        }

        let (mut ie, mut term) = (None, None);
        for separator in ['{', ','] {
            separate(&mut input, separator)?;
            if field(&mut input, r#""ie":"#) {
                ie = Some(index(&mut input)?);
            } else if field(&mut input, r#""lam":"#) {
                term = Some(("lam", binder(&mut input)?));
            } else if field(&mut input, r#""forallE":"#) {
                term = Some(("forallE", binder(&mut input)?));
            } else {
                return None;
            }
        }
        if !matches!(input, "}" | "}\n") {
            return None;
        }
        match term? {
            ("lam", lam) => Some(Self::Lam { ie: ie?, lam }),
            ("forallE", forall_e) => Some(Self::Pi { ie: ie?, forall_e }),
            _ => None,
        }
    }

    fn indexed(first: Field, second: Field) -> Option<Self> {
        let pair = match first {
            Field::In(_) | Field::Ie(_) | Field::Il(_) => (first, second),
            _ => (second, first),
        };
        Some(match pair {
            (Field::In(r#in), Field::Str(str)) => Self::Str { r#in, str },
            (Field::In(r#in), Field::Num(num)) => Self::Num { r#in, num },
            (Field::Ie(ie), Field::Sort(sort)) => Self::Sort { ie, sort },
            (Field::Ie(ie), Field::Bvar(bvar)) => Self::BVar { ie, bvar },
            (Field::Ie(ie), Field::ForallE(forall_e)) => Self::Pi { ie, forall_e },
            (Field::Ie(ie), Field::Lam(lam)) => Self::Lam { ie, lam },
            (Field::Ie(ie), Field::App(app)) => Self::App { ie, app },
            (Field::Ie(ie), Field::Const(constant)) => Self::Const { ie, constant },
            (Field::Ie(ie), Field::NatVal(digits)) => Self::NatVal { ie, digits },
            (Field::Il(il), Field::Succ(succ)) => Self::Succ { il, succ },
            (Field::Il(il), Field::Max(max)) => Self::Max { il, max },
            (Field::Il(il), Field::Imax(imax)) => Self::Imax { il, imax },
            (Field::Il(il), Field::Param(param)) => Self::Param { il, param },
            (Field::Ie(ie), field) => Self::OtherExpr {
                ie,
                expr: match field {
                    Field::LetE(value) => OtherExpr::LetE(value),
                    Field::Proj(value) => OtherExpr::Proj(value),
                    Field::Mdata(value) => OtherExpr::Mdata(value),
                    Field::Literal(_value) => OtherExpr::Literal,
                    _ => return None,
                },
            },
            _ => return None,
        })
    }
}

#[derive(Hash, PartialEq, Eq)]
enum Component {
    Str(String),
    Num(u64),
}

#[derive(Debug, Eq, PartialEq)]
pub enum Record {
    Metadata,
    Name(NameId),
    Level(LevelId),
    Expr(ExprId),
    Theorem(Theorem),
    Definition(Theorem),
    Structure(structure::CheckedGroup),
}

pub struct Decoder<R> {
    #[cfg(test)]
    pub decoded: usize,
    #[cfg(test)]
    pub published_groups: usize,
    #[cfg(test)]
    position: usize,
    input: R,
    line: String,
    version: Option<Version>,
    names: Vec<NameId>,
    canonical: HashMap<(NameId, Component), NameId>,
    naturals: HashMap<Arc<[u8]>, u32>,
}

impl<R: BufRead> Decoder<R> {
    #[cfg(test)]
    pub(super) fn current_record(&self) -> (usize, &str) {
        (self.position, &self.line)
    }

    pub(super) fn allows_scoped_products(&self, declaration: &Theorem) -> bool {
        self.version
            .is_some_and(|version| version.allows_scoped_products(declaration.params.len()))
    }

    pub fn new(input: R) -> Self {
        Self {
            #[cfg(test)]
            decoded: 0,
            #[cfg(test)]
            published_groups: 0,
            #[cfg(test)]
            position: 0,
            input,
            line: String::new(),
            version: None,
            names: vec![NameId(0)],
            canonical: HashMap::new(),
            naturals: HashMap::new(),
        }
    }

    pub(crate) fn child(&self, parent: NameId, child: &str) -> Option<NameId> {
        self.canonical
            .get(&(parent, Component::Str(child.into())))
            .copied()
    }

    fn name(&self, index: u32) -> Result<NameId, CheckError> {
        self.names
            .get(index as usize)
            .copied()
            .ok_or(Malformed("unknown name"))
    }

    fn add_name(
        &mut self,
        index: u32,
        pre: u32,
        component: Component,
    ) -> Result<Record, CheckError> {
        if index as usize != self.names.len() {
            return Err(Malformed("nonconsecutive name index"));
        }
        let prefix = self.name(pre)?;
        let id = *self
            .canonical
            .entry((prefix, component))
            .or_insert(NameId(index));
        self.names.push(id);
        Ok(Record::Name(id))
    }

    fn binder(&self, arena: &Arena, binder: Binder) -> Result<(ExprId, ExprId), CheckError> {
        self.name(binder.name)?;
        if !matches!(
            binder.binder_info.as_ref(),
            "default" | "implicit" | "strictImplicit" | "instImplicit"
        ) {
            return Err(Malformed("unknown binder information"));
        }
        Ok((arena.resolve(binder.r#type)?, arena.resolve(binder.body)?))
    }

    fn other_expr(
        &self,
        arena: &mut Arena,
        ie: u32,
        expr: OtherExpr,
    ) -> Result<ExprId, CheckError> {
        match expr {
            OtherExpr::LetE(Object(binding)) => {
                self.name(binding.name)?;
                let ty = arena.resolve(binding.r#type)?;
                let value = arena.resolve(binding.value)?;
                let body = arena.resolve(binding.body)?;
                return arena.push_pending(ie, Expr::Let { ty, value, body });
            }
            OtherExpr::Proj(Object(projection)) => {
                let (owner, index, receiver) = self.projection(arena, projection)?;
                return arena.push_pending(
                    ie,
                    Expr::Proj {
                        owner,
                        index,
                        receiver,
                    },
                );
            }
            OtherExpr::Mdata(Object(metadata)) => {
                arena.resolve(metadata.expr)?;
            }
            OtherExpr::Literal => {}
        }
        Err(Unsupported("expression"))
    }

    fn projection(
        &self,
        arena: &Arena,
        projection: Projection,
    ) -> Result<(NameId, usize, ExprId), CheckError> {
        Ok((
            self.name(projection.type_name)?,
            projection.idx as usize,
            arena.resolve(projection.r#struct)?,
        ))
    }

    fn names(&self, indices: Vec<u32>) -> Result<(), CheckError> {
        for index in indices {
            self.name(index)?;
        }
        Ok(())
    }

    fn single(&self, arena: &Arena, decl: Thm) -> Result<Theorem, CheckError> {
        let name = self.name(decl.name)?;
        let ty = arena.resolve(decl.r#type)?;
        let value = arena.resolve(decl.value)?;
        let contains_name = if let [member] = decl.all.as_slice() {
            self.name(*member)? == name
        } else {
            let mut members = std::collections::HashSet::new();
            for &member in &decl.all {
                if !members.insert(self.name(member)?) {
                    return Err(Malformed("duplicate declaration group member"));
                }
            }
            members.contains(&name)
        };
        if !contains_name {
            return Err(Malformed("invalid declaration group"));
        }
        let params = decl
            .level_params
            .into_iter()
            .map(|index| self.name(index))
            .collect::<Result<_, _>>()?;
        if decl.all.len() != 1 {
            return Err(Unsupported("mutual declaration"));
        }
        Ok(Theorem {
            name,
            params,
            ty,
            value,
        })
    }

    fn decl_refs(&self, arena: &Arena, decl: DeclRefs) -> Result<(), CheckError> {
        self.name(decl.name)?;
        arena.resolve(decl.r#type)?;
        self.names(decl.level_params)
    }

    pub fn next_record(
        &mut self,
        arena: &mut Arena,
        declarations: &crate::Declarations,
    ) -> Result<Option<Record>, CheckError> {
        self.line.clear();
        if self
            .input
            .read_line(&mut self.line)
            .map_err(|_| Malformed("input read failure"))?
            == 0
        {
            return Ok(None);
        }
        #[cfg(test)]
        {
            self.position += 1;
        }
        let line = match self.version {
            Some(Version::V31) => v31::decode(&self.line, arena)?,
            None | Some(Version::V32) => Line::canonical_binder(&self.line)
                .map_or_else(|| serde_json::from_str(&self.line), Ok)
                .map_err(|_| Malformed("invalid export record"))?,
        };
        #[cfg(test)]
        {
            self.decoded += 1;
        }
        if self.version.is_none() && !matches!(line, Line::Header { .. }) {
            return Err(Malformed("missing metadata header"));
        }
        let record = match line {
            Line::Header { meta: Object(meta) } => {
                if self.version.is_some() {
                    return Err(Malformed("invalid metadata header"));
                }
                self.version = Some(Version::parse(meta.format.0.version.as_bytes())?);
                Record::Metadata
            }
            Line::Str {
                r#in,
                str: Object(name),
            } => self.add_name(r#in, name.pre, Component::Str(name.str))?,
            Line::Num {
                r#in,
                num: Object(name),
            } => self.add_name(r#in, name.pre, Component::Num(name.number))?,
            Line::Sort { ie, sort } => {
                let level = arena.levels.resolve(sort)?;
                Record::Expr(arena.push(ie, Expr::Sort(level))?)
            }
            Line::BVar { ie, bvar } => Record::Expr(arena.push(ie, Expr::BVar(bvar as usize))?),
            Line::NatVal { ie, digits } => {
                arena.check_next(ie)?;
                let value = crate::natural::decode(digits.as_bytes(), arena.nat.as_ref(), |key| {
                    *self
                        .naturals
                        .entry(key.into())
                        .or_insert_with_key(|digits| {
                            let index = arena.digits.len() as u32;
                            arena.digits.push(Arc::clone(digits));
                            index
                        })
                })?;
                Record::Expr(arena.push(ie, value)?)
            }
            Line::Pi {
                ie,
                forall_e: Object(binder),
            } => {
                let (domain, body) = self.binder(arena, binder)?;
                Record::Expr(arena.push(ie, Expr::Pi { domain, body })?)
            }
            Line::Lam {
                ie,
                lam: Object(binder),
            } => {
                let (domain, body) = self.binder(arena, binder)?;
                Record::Expr(arena.push(ie, Expr::Lam { domain, body })?)
            }
            Line::App {
                ie,
                app: Object(app),
            } => {
                let function = arena.resolve(app.r#fn)?;
                let argument = arena.resolve(app.arg)?;
                Record::Expr(arena.push(ie, Expr::App { function, argument })?)
            }
            Line::Const {
                ie,
                constant: Object(constant),
            } => {
                let name = self.name(constant.name)?;
                let levels = constant
                    .us
                    .into_iter()
                    .map(|level| arena.levels.resolve(level))
                    .collect::<Result<_, _>>()?;
                if self.version == Some(Version::V31) {
                    arena.check_next(ie)?;
                    return Err(Unsupported("3.1.0 constant"));
                }
                Record::Expr(arena.push(ie, Expr::Const { name, levels })?)
            }
            Line::Theorem { thm: Object(thm) } => Record::Theorem(self.single(arena, thm)?),
            Line::Definition { def: Object(def) } => {
                let declaration = self.single(
                    arena,
                    Thm {
                        name: def.name,
                        level_params: def.level_params,
                        r#type: def.r#type,
                        value: def.value,
                        all: def.all,
                    },
                )?;
                match def.hints {
                    Hints::Regular(_height) => {}
                    Hints::Tag(tag) if matches!(tag.as_str(), "opaque" | "abbrev") => {}
                    _ => return Err(Malformed("invalid reducibility hint")),
                }
                match def.safety.as_str() {
                    "safe" => Record::Definition(declaration),
                    "unsafe" | "partial" => return Err(Unsupported("definition safety")),
                    _ => return Err(Malformed("unknown definition safety")),
                }
            }
            Line::Axiom {
                axiom: Object(axiom),
            } => {
                self.name(axiom.name)?;
                arena.resolve(axiom.r#type)?;
                self.names(axiom.level_params)?;
                return Err(Unsupported("axiom"));
            }
            Line::Succ { il, succ } => {
                let level = Level::Succ(arena.levels.resolve(succ)?);
                Record::Level(arena.levels.push(il, level)?)
            }
            Line::Max {
                il,
                max: [left, right],
            } => {
                let level = Level::Max(arena.levels.resolve(left)?, arena.levels.resolve(right)?);
                Record::Level(arena.levels.push(il, level)?)
            }
            Line::Imax {
                il,
                imax: [left, right],
            } => {
                let level = Level::IMax(arena.levels.resolve(left)?, arena.levels.resolve(right)?);
                Record::Level(arena.levels.push(il, level)?)
            }
            Line::Param { il, param } => {
                Record::Level(arena.levels.push(il, Level::Param(self.name(param)?))?)
            }
            Line::OtherExpr { ie, expr } => {
                arena.check_next(ie)?;
                Record::Expr(self.other_expr(arena, ie, expr)?)
            }
            Line::Opaque {
                opaque: Object(opaque),
            } => {
                self.decl_refs(arena, opaque.decl)?;
                arena.resolve(opaque.value)?;
                self.names(opaque.all)?;
                return Err(Unsupported("declaration"));
            }
            Line::Quot { quot: Object(quot) } => {
                self.decl_refs(arena, quot.decl)?;
                return Err(Unsupported("declaration"));
            }
            Line::Inductive {
                inductive: Object(group),
            } => {
                group.check_structure(self, arena)?;
                Record::Structure(group.check_semantics(self, arena, declarations)?)
            }
        };
        Ok(Some(record))
    }
}

#[cfg(test)]
mod binder_tests {
    use super::*;

    const LAM: &str = r#"{"ie":7,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}"#;
    const BINDERS: [&str; 4] = [
        LAM,
        r#"{"forallE":{"binderInfo":"default","body":5,"name":2,"type":0},"ie":7}"#,
        r#"{"ie":7,"forallE":{"name":2,"type":0,"body":5,"binderInfo":"default"}}"#,
        r#"{"lam":{"type":0,"name":2,"binderInfo":"default","body":5},"ie":7}"#,
    ];

    fn fields(line: Line) -> (&'static str, u32, u32, u32, u32, String) {
        let (kind, ie, binder) = match line {
            Line::Lam { ie, lam } => ("lam", ie, lam.0),
            Line::Pi { ie, forall_e } => ("forallE", ie, forall_e.0),
            _ => panic!("expected binder"),
        };
        (
            kind,
            ie,
            binder.name,
            binder.r#type,
            binder.body,
            binder.binder_info.to_string(),
        )
    }

    #[test]
    fn canonical_matches_typed() {
        for line in BINDERS {
            for input in [
                line.to_owned(),
                format!("{line}\n"),
                line.replace(',', ", ").replace(':', ": "),
                line.replace('5', "4294967295"),
            ] {
                let fast = Line::canonical_binder(&input).expect("canonical binder");
                assert_eq!(fields(fast), fields(serde_json::from_str(&input).unwrap()));
            }
        }
    }

    fn compare_suffix(line: &str, expected: Result<(), CheckError>) {
        let valid = include_str!("../tests/fixtures/identity.ndjson");
        let check = |suffix: &str| crate::check_export(format!("{valid}{suffix}").as_bytes());
        let general = format!(" {line}");
        assert!(Line::canonical_binder(&general).is_none());
        assert_eq!(check(&general), expected, "general: {line:?}");
        assert_eq!(check(line), expected, "specialized: {line:?}");
    }

    #[test]
    fn binder_stream_verdicts() {
        for line in BINDERS {
            compare_suffix(line, Ok(()));
            compare_suffix(&format!("{line}\r\n"), Ok(()));
            compare_suffix(&line.replace(':', " :\t"), Ok(()));
            compare_suffix(&line.replace("body", r#"b\u006fdy"#), Ok(()));
            for info in [
                r#"de\u0066ault"#,
                "implicit",
                "strictImplicit",
                "instImplicit",
            ] {
                compare_suffix(&line.replace("default", info), Ok(()));
            }
            compare_suffix(
                &line.replace("default", "other"),
                Err(Malformed("unknown binder information")),
            );
            compare_suffix(
                &line.replace('7', "8"),
                Err(Malformed("nonconsecutive expression index")),
            );
            compare_suffix(
                &line.replace('5', "7"),
                Err(Malformed("unknown expression")),
            );
            compare_suffix(
                &line.replace('0', "8"),
                Err(Malformed("unknown expression")),
            );
            compare_suffix(
                &line.replace('2', "9").replace('5', "8"),
                Err(Malformed("unknown name")),
            );
            compare_suffix(
                &line.replace('7', "9").replace('0', "7"),
                Err(Malformed("unknown expression")),
            );
            compare_suffix(
                &line.replace('2', "9").replace("default", "other"),
                Err(Malformed("unknown name")),
            );
        }
        compare_suffix(
            &format!("{LAM}\n{{"),
            Err(Malformed("invalid export record")),
        );
    }

    #[test]
    fn canonical_binder_requires_exact_keys() {
        for line in BINDERS {
            for key in ["ie", "lam", "forallE", "name", "type", "body", "binderInfo"] {
                let token = format!(r#""{key}":"#);
                if !line.contains(&token) {
                    continue;
                }
                for (offset, _) in token.char_indices() {
                    for replacement in ["", "x", "λ", "💡", ":", "\""] {
                        let mut changed = token.clone();
                        changed.replace_range(offset..=offset, replacement);
                        if changed == token {
                            continue;
                        }
                        let input = line.replace(&token, &changed);
                        assert!(Line::canonical_binder(&input).is_none(), "{input}");
                        assert!(serde_json::from_str::<Line>(&input).is_err(), "{input}");
                    }
                }
            }
        }
    }

    #[test]
    fn noncanonical_keys_use_typed_decoder() {
        for line in BINDERS {
            for key in ["ie", "binderInfo", "body", "name", "type", "lam", "forallE"] {
                if !line.contains(key) {
                    continue;
                }
                let escaped = format!("\\u{:04x}{}", key.as_bytes()[0], &key[1..]);
                let input = line.replace(key, &escaped);
                assert!(Line::canonical_binder(&input).is_none());
                compare_suffix(&input, Ok(()));
                for extra in ["λ", ":", r#"\""#] {
                    let input = line.replace(key, &format!("{key}{extra}"));
                    assert!(Line::canonical_binder(&input).is_none());
                    compare_suffix(&input, Err(Malformed("invalid export record")));
                }
            }
        }
    }

    #[test]
    fn malformed_binders_fall_back() {
        let reject = |input: &str| {
            assert!(Line::canonical_binder(input).is_none(), "{input:?}");
            assert!(serde_json::from_str::<Line>(input).is_err(), "{input:?}");
            compare_suffix(input, Err(Malformed("invalid export record")));
        };
        reject(r#"{"ie":7,"ie":7}"#);
        let payload = LAM.strip_prefix(r#"{"ie":7,"#).unwrap();
        let field = payload.strip_suffix('}').unwrap();
        reject(&format!("{{{field},{field}}}"));
        for line in BINDERS {
            for end in 1..line.len() {
                reject(&line[..end]);
            }
            for digit in ['7', '5', '2', '0'] {
                for bad in [
                    "",
                    "01",
                    "00",
                    "+1",
                    "-1",
                    "1.0",
                    "1e0",
                    "4294967295x",
                    "4294967296",
                    "10000000000",
                    "18446744073709551616",
                ] {
                    reject(&line.replace(digit, bad));
                }
            }
            for bad in [
                r#""extra":1,"body""#,
                r#""body":5,"body""#,
                r#""b\u006fdy":5,"body""#,
            ] {
                reject(&line.replace(r#""body""#, bad));
            }
            for bad in [r#"\ud800"#, r#"\q"#, "\0", "\t"] {
                reject(&line.replace("default", bad));
            }
            reject(&line.replace("name", "body"));
            reject(&line.replace("type", "name"));
            reject(&line.replace("body", "type"));
            reject(&line.replace(r#""binderInfo":"default""#, r#""body":5"#));
            reject(&line.replace(',', ",\u{a0}"));
            reject(&line.replace(r#""ie":7"#, r#""ie":7,"ie":7"#));
            reject(&line.replace(r#""ie":7"#, r#""ie":7,"extra":0"#));
            reject(&format!("{line}{{}}"));
            reject(&format!("{line}x"));
        }
    }
}

#[test]
fn incremental_shared_decode() {
    use std::io::{self, Read};

    #[derive(Default)]
    struct Gate {
        available: &'static [u8],
        premature: usize,
        eof: bool,
    }

    impl Read for Gate {
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            let count = self.fill_buf()?.read(buffer)?;
            self.consume(count);
            Ok(count)
        }
    }

    impl BufRead for Gate {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            if self.available.is_empty() && !self.eof {
                self.premature += 1;
                return Err(io::Error::other(
                    "attempted to read beyond the current line",
                ));
            }
            Ok(self.available)
        }

        fn consume(&mut self, count: usize) {
            self.available = &self.available[count..];
        }
    }

    let fixture = include_bytes!("../tests/fixtures/identity.ndjson");
    let mut lines = fixture.split_inclusive(|byte| *byte == b'\n');
    let mut decoder = Decoder::new(Gate {
        available: lines.next().unwrap(),
        ..Gate::default()
    });
    let mut arena = Arena::default();
    let declarations = crate::Declarations::new();
    assert_eq!(
        decoder.next_record(&mut arena, &declarations),
        Ok(Some(Record::Metadata))
    );
    assert_eq!(decoder.input.premature, 0);
    for (offset, line) in lines.enumerate() {
        assert!(decoder.input.available.is_empty());
        decoder.input.available = line;
        let record = decoder.next_record(&mut arena, &declarations);
        assert_eq!(decoder.input.premature, 0);
        let expected = match offset {
            0 => Record::Name(NameId(1)),
            1 => Record::Name(NameId(2)),
            2 => Record::Expr(arena.resolve(0).unwrap()),
            3 => Record::Name(NameId(3)),
            4..=9 => Record::Expr(arena.resolve(offset as u32 - 3).unwrap()),
            10 => Record::Theorem(Theorem {
                name: NameId(1),
                params: Vec::new(),
                ty: arena.resolve(4).unwrap(),
                value: arena.resolve(6).unwrap(),
            }),
            _ => unreachable!(),
        };
        assert_eq!(record, Ok(Some(expected)));
    }
    assert!(decoder.input.available.is_empty());
    arena.check_next(7).unwrap();
    let Expr::Lam { domain, body } = *arena.get(arena.resolve(5).unwrap()) else {
        panic!("expected inner lambda");
    };
    assert_eq!(domain, arena.resolve(1).unwrap());
    assert_eq!(domain, body);
    assert!(std::ptr::eq(arena.get(domain), arena.get(body)));
    assert_eq!(*arena.get(body), Expr::BVar(0));
    decoder.input.eof = true;
    assert_eq!(decoder.next_record(&mut arena, &declarations), Ok(None));
}
