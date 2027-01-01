use super::{Checked, Checker, Id, Invalid, NameId, Node, Unsupported};
use crate::term::projection_field;

impl Checker<'_> {
    pub(super) fn projection_type(
        &mut self,
        owner: NameId,
        index: usize,
        receiver: Id,
        fuel: usize,
    ) -> Checked<Id> {
        const MISSING: crate::CheckError = Unsupported("no verified projection descriptor");
        if !self.declarations.contains_key(&owner) {
            return Err(MISSING);
        }
        let ty = self.infer(receiver, fuel)?;
        let ty = self.whnf(ty, fuel)?;
        let (head, arguments) = self.spine(ty)?;
        let Node::Const(name, levels) = self.nodes[head] else {
            return Err(Invalid("projection receiver"));
        };
        let info = self
            .declarations
            .get(&name)
            .and_then(|family| family.inductive.as_deref())
            .ok_or(MISSING)?;
        let [constructor] = info.constructors.as_slice() else {
            return Err(Invalid("not a structure"));
        };
        if info.num_indices != 0 {
            return Err(MISSING);
        }
        if !info.has_projections {
            return Err(Invalid("projection disabled"));
        }
        projection_field(
            owner,
            info.family,
            name,
            info.num_params,
            arguments.len(),
            constructor.num_fields,
            index,
        )?;
        let signature = self.lookup(constructor.name)?;
        let mut telescope = self.instance(signature.ty, signature, levels)?;
        for argument in arguments {
            let Node::Pi(_, body) = self.nodes[telescope] else {
                return Err(MISSING);
            };
            telescope = self.instantiate(body, argument)?;
        }
        for earlier in 0..index {
            let Node::Pi(_, body) = self.nodes[telescope] else {
                return Err(MISSING);
            };
            let projection = self.intern(Node::Proj(owner, earlier, receiver));
            telescope = self.instantiate(body, projection)?;
        }
        let Node::Pi(field, _) = self.nodes[telescope] else {
            return Err(MISSING);
        };
        Ok(field)
    }
}
