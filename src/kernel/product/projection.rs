use super::{Checked, Checker, Edit, Id, Invalid, NameId, Node, Unsupported};
use crate::term::projection_field;

impl Checker<'_> {
    pub(super) fn projection_type(
        &mut self,
        owner: NameId,
        index: usize,
        receiver: Id,
        ty: Id,
        fuel: usize,
    ) -> Checked<Id> {
        const MISSING: crate::CheckError = Unsupported("no verified projection descriptor");
        if !self.store.declarations.contains_key(&owner) {
            return Err(MISSING);
        }
        let ty = self.whnf(ty, fuel)?;
        let (head, arguments) = self.spine(ty)?;
        let Node::Const(name, levels) = self.store.nodes[head] else {
            return Err(Invalid("projection receiver"));
        };
        let declarations = self.store.declarations;
        let info = declarations
            .get(&name)
            .and_then(|family| family.inductive.as_deref())
            .filter(|info| info.family == name)
            .ok_or(MISSING)?;
        if owner != name {
            return Err(Invalid("projection receiver type mismatch"));
        }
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
        let signature = declarations.get(&constructor.name).ok_or(MISSING)?;
        let mut telescope = self.instance(signature.ty, signature, levels)?;
        for argument in arguments {
            let Node::Pi(_, body) = self.store.nodes[telescope] else {
                return Err(MISSING);
            };
            telescope = self.store.rewrite(body, Edit::Substitute(argument))?;
        }
        for earlier in 0..index {
            let Node::Pi(_, body) = self.store.nodes[telescope] else {
                return Err(MISSING);
            };
            let projection = self.store.intern(Node::Proj(owner, earlier, receiver));
            telescope = self.store.rewrite(body, Edit::Substitute(projection))?;
        }
        let Node::Pi(field, _) = self.store.nodes[telescope] else {
            return Err(MISSING);
        };
        Ok(field)
    }
}
