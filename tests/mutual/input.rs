include!("../../examples/recursive/input.rs");

use super::mutual::{Declaration, FamilyInput, Level, Member, ValidatedFamily, validate_family};

pub struct Fixture {
    pub members: Vec<Member>,
    pub nodes: Vec<Node>,
    pub levels: Vec<Level>,
}

impl Fixture {
    pub fn check(&self, occupied: impl Fn(usize) -> bool) -> Result<ValidatedFamily> {
        validate_family(&FamilyInput {
            members: &self.members,
            nodes: &self.nodes,
            levels: &self.levels,
            occupied: &occupied,
        })
    }

    pub fn validate(&self) -> Result<ValidatedFamily> {
        self.check(|_| false)
    }
}

impl Tables {
    fn names_of(&self, ids: &Value) -> Result<Vec<usize>> {
        array(ids)?.iter().map(|id| self.name(id)).collect()
    }

    fn declaration(&self, raw: &Value, count: &str) -> Result<Declaration> {
        if raw["isUnsafe"] != false {
            return Err(Unsupported("unsafe declaration"));
        }
        Ok(Declaration {
            name: self.name(&raw["name"])?,
            universes: self.names_of(&raw["levelParams"])?,
            params: index(&raw["numParams"])?,
            extra: index(&raw[count])?,
            ty: self.expr(&raw["type"])?,
        })
    }

    fn group(&self, raw: &Value) -> Result<Vec<Member>> {
        keys(raw, 3)?;
        let types = array(&raw["types"])?;
        let ids = types
            .iter()
            .map(|ty| self.name(&ty["name"]))
            .collect::<Result<Vec<_>>>()?;
        let mut ctors = HashMap::new();
        for ctor in array(&raw["ctors"])? {
            if ctors.insert(self.name(&ctor["name"])?, ctor).is_some() {
                return Err(Malformed("duplicate constructor"));
            }
        }
        let mut recs = Vec::new();
        for rec in array(&raw["recs"])? {
            if self.names_of(&rec["all"])? != ids || rec["isUnsafe"] != false {
                return Err(Unsupported("recursor group"));
            }
            recs.push(self.name(&rec["name"])?);
        }
        let mut members = Vec::new();
        for ty in types {
            if index(&ty["numNested"])? != 0 {
                return Err(Unsupported("nested inductive"));
            }
            let decl = self.declaration(ty, "numIndices")?;
            let recursor = self.recursor(decl.name)?;
            if self.names_of(&ty["all"])? != ids || !recs.contains(&recursor) {
                return Err(Malformed("inconsistent group"));
            }
            let mut constructors = Vec::new();
            for name in self.names_of(&ty["ctors"])? {
                let ctor = ctors
                    .remove(&name)
                    .ok_or(Malformed("missing constructor"))?;
                if self.name(&ctor["induct"])? != decl.name
                    || index(&ctor["cidx"])? != constructors.len()
                {
                    return Err(Malformed("constructor ownership"));
                }
                constructors.push(self.declaration(ctor, "numFields")?);
            }
            members.push(Member {
                decl,
                recursor,
                constructors,
            });
        }
        if !ctors.is_empty() || recs.len() != members.len() {
            return Err(Malformed("unlisted group declaration"));
        }
        Ok(members)
    }
}

pub fn decode(stream: &str, group: usize) -> Result<Fixture> {
    let mut tables = Tables::default();
    let mut levels = vec![Level {
        parameter: 0,
        offset: 0,
    }];
    let mut groups = 0;
    for (position, line) in stream.lines().enumerate() {
        let Record(raw) = serde_json::from_str(line).map_err(|_| Malformed("export record"))?;
        if position == 0 {
            if raw["meta"]["format"]["version"] != "3.2.0" {
                return Err(Unsupported("export format"));
            }
        } else if let Some(inductive) = raw.get("inductive") {
            if groups == group {
                let members = tables.group(inductive)?;
                return Ok(Fixture {
                    members,
                    nodes: tables.nodes,
                    levels,
                });
            }
            groups += 1;
        } else {
            tables.push(&raw)?;
            if let Some(param) = raw.get("param") {
                let parameter = tables.name(param)?;
                assert_eq!(tables.level(json!({"param":parameter}))?, levels.len());
                levels.push(Level {
                    parameter,
                    offset: 0,
                });
            } else if let Some(succ) = raw.get("succ") {
                let mut level = levels[index(succ)?];
                level.offset += 1;
                levels.push(level);
            }
        }
    }
    Err(Malformed("missing fixture group"))
}
