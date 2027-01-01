use super::{CONVERSION, Checked, Checker, Edit, ExprId, Id, NameId, Node, Unsupported};
use crate::term::projection_field;

impl Checker<'_> {
    pub(super) fn project(
        &mut self,
        owner: NameId,
        index: usize,
        receiver: ExprId,
        fuel: usize,
    ) -> Checked<(Id, Id)> {
        const MISSING: crate::CheckError = Unsupported("no verified projection descriptor");
        let declarations = self.store.declarations;
        let info = declarations
            .get(&owner)
            .and_then(|family| family.inductive.as_deref())
            .filter(|info| info.family == owner)
            .ok_or(MISSING)?;
        let [constructor] = info.constructors.as_slice() else {
            return Err(MISSING);
        };
        if !info.has_projections || info.num_indices != 0 {
            return Err(MISSING);
        }
        let (receiver, ty) = self.infer(receiver, fuel)?;
        let mut head = self.store.whnf(&mut self.scope, ty)?;
        let mut arguments = Vec::new();
        while let Node::App(function, argument) = self.store.nodes[head] {
            self.store.visit()?;
            arguments.push(argument);
            head = function;
        }
        let Node::Const(name, levels) = self.store.nodes[head] else {
            return Err(CONVERSION);
        };
        let name = NameId(name);
        if name != owner
            && !declarations.get(&name).is_some_and(|decl| {
                decl.inductive
                    .as_deref()
                    .is_some_and(|info| info.family == name)
            })
        {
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
        let signature = declarations.get(&constructor.name).ok_or(MISSING)?;
        let mut telescope =
            self.store
                .instantiate_signature(&mut self.scope, signature, signature.ty, levels)?;
        for argument in arguments.into_iter().rev() {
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
        Ok((receiver, field))
    }
}
