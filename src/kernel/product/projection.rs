use super::{CONVERSION, Checked, Checker, Id, NameId, Node, Unsupported};
use crate::term::projection_field;

impl Checker<'_> {
    pub(super) fn project(
        &mut self,
        owner: NameId,
        index: usize,
        receiver: Id,
        fuel: usize,
    ) -> Checked<Id> {
        const MISSING: crate::CheckError = Unsupported("no verified projection descriptor");
        let info = self
            .declarations
            .get(&owner)
            .and_then(|family| family.inductive.as_deref())
            .ok_or(MISSING)?;
        let [constructor] = info.constructors.as_slice() else {
            return Err(MISSING);
        };
        if !info.has_projections || info.num_indices != 0 {
            return Err(MISSING);
        }
        let ty = self.infer(receiver, fuel)?;
        let mut head = self.whnf(ty, fuel)?;
        let mut arguments = Vec::new();
        while let Node::App(function, argument) = self.nodes[head] {
            arguments.push(argument);
            head = function;
        }
        let Node::Const(name, levels) = self.nodes[head] else {
            return Err(CONVERSION);
        };
        if name != owner && self.lookup(name)?.inductive.is_none() {
            return Err(CONVERSION);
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
        let mut telescope = self.instance(signature.ty, &signature.params, levels)?;
        for argument in arguments.into_iter().rev() {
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
