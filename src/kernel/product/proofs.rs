use super::*;

#[kani::proof]
fn formation() {
    let domain: Node = kani::any();
    let body: Node = kani::any();
    let result = domain.universe().and_then(|level| {
        body.product_sort(level, |left, right| {
            Ok(if right == 0 { 0 } else { left.max(right) })
        })
    });
    if let (Node::Sort(left), Node::Sort(right)) = (domain, body) {
        let expected = if right != 0 && left > right {
            left
        } else {
            right
        };
        assert_eq!(result, Ok(Node::Sort(expected)));
        kani::cover!(left > 0 && right == 0);
        kani::cover!(left > right && right > 0);
    } else {
        assert!(result.is_err());
        kani::cover!(matches!(body, Node::Sort(_)));
        kani::cover!(matches!(domain, Node::Sort(_)));
    }
}

#[kani::proof]
fn scoped_lookup() {
    let rows: [Id; 8] = kani::any();
    let depth: usize = kani::any();
    let index: usize = kani::any();
    kani::assume(depth <= rows.len());
    let result = binding(&rows[..depth], index);
    if index >= depth {
        assert!(result.is_err());
        kani::cover!(index == usize::MAX);
    } else {
        let position = depth - 1 - index;
        assert_eq!(result, Ok((rows[position], depth - position)));
        kani::cover!(depth == 8 && index == 7);
    }
}

#[kani::proof]
fn application() {
    let function: Node = kani::any();
    let argument: Id = kani::any();
    let actual: Id = kani::any();
    let result = function.application(argument, actual, |_, _| CONVERSION);
    match function {
        Node::Pi(domain, body) if domain == actual => {
            assert_eq!(result, Ok((body, Edit::Substitute(argument))));
            kani::cover!(argument != actual);
        }
        _ => {
            assert!(result.is_err());
            kani::cover!(matches!(function, Node::Pi(..)));
        }
    }
}

#[kani::proof]
fn binder_cutoffs() {
    let node: Node = kani::any();
    let depth: usize = kani::any();
    kani::assume(depth < DEPTH);
    let (left, right) = match node {
        Node::Pi(left, right) | Node::Lam(left, right) | Node::App(left, right) => (left, right),
        _ => return,
    };
    let first: Id = kani::any();
    let second: Id = kani::any();
    let mut calls = 0;
    let result = node.map_children(depth, |child, cutoff| {
        calls += 1;
        if calls == 1 {
            assert_eq!((child, cutoff), (left, depth));
            Ok(first)
        } else {
            let binds = !matches!(node, Node::App(..));
            assert_eq!((child, cutoff), (right, depth + usize::from(binds)));
            Ok(second)
        }
    });
    assert_eq!(calls, 2);
    match node {
        Node::Pi(..) => assert_eq!(result, Ok(Node::Pi(first, second))),
        Node::Lam(..) => assert_eq!(result, Ok(Node::Lam(first, second))),
        _ => assert_eq!(result, Ok(Node::App(first, second))),
    }
    kani::cover!(left == right && first != second && matches!(node, Node::Pi(..)));
    kani::cover!(depth == DEPTH - 1 && matches!(node, Node::Lam(..)));
    kani::cover!(matches!(node, Node::App(..)));
}

#[kani::proof]
fn unaffected_edits() {
    let node: Node = kani::any();
    let depth: usize = kani::any();
    kani::assume(depth < usize::from(u8::MAX));
    let edit: Edit = kani::any();
    let selected: Id = kani::any();
    let [first, other]: [u8; 2] = kani::any();
    let bound = |child| if child == selected { first } else { other };
    let loose = node.loose_bound(bound);
    let skip = edit.unaffected(loose, depth);
    if let Node::Var(index) = node {
        assert_eq!(loose == u8::MAX, index >= 254);
        assert_eq!(skip, edit == Edit::Lift(0) || index < depth);
        if skip {
            assert_eq!(edit.variable(index, depth, |_, _| unreachable!()), Ok(node));
        }
        kani::cover!(index == usize::MAX && !skip);
        return;
    }
    let mut below = true;
    let mapped = node.map_children(depth, |child, cutoff| {
        if bound(child) == u8::MAX {
            assert_eq!(loose, u8::MAX);
        }
        below &= bound(child) != u8::MAX && usize::from(bound(child)) <= cutoff;
        Ok(child)
    });
    assert_eq!(skip, edit == Edit::Lift(0) || below);
    assert_eq!(mapped, Ok(node));
    kani::cover!(skip && !below);
    kani::cover!(
        matches!(node, Node::Pi(_, body) if usize::from(bound(body)) == depth + 1) && below
    );
    kani::cover!(
        matches!(node, Node::Lam(domain, _) if usize::from(bound(domain)) == depth + 1) && !skip
    );
    kani::cover!(matches!(node, Node::App(_, arg) if usize::from(bound(arg)) > depth) && !skip);
}

#[kani::proof]
fn root_rewrite_keys() {
    let id: Id = kani::any();
    let edit: Edit = kani::any();
    let depth: usize = kani::any();
    let fuel: usize = kani::any();
    let stored: (Id, Edit) = kani::any();
    let hit = edit.root_key(id, depth, fuel) == Some(stored);
    let same_edit = match (edit, stored.1) {
        (Edit::Lift(left), Edit::Lift(right)) => left == right,
        (Edit::Substitute(left), Edit::Substitute(right)) => left == right,
        _ => false,
    };
    assert_eq!(
        hit,
        depth == 0 && fuel == DEPTH && id == stored.0 && same_edit
    );
    kani::cover!(hit && matches!(edit, Edit::Substitute(_)));
    kani::cover!(!hit && depth > 0 && stored == (id, edit));
    kani::cover!(!hit && depth == 0 && fuel < DEPTH && stored == (id, edit));
}

#[kani::proof]
fn variable_edits() {
    let index: usize = kani::any();
    let depth: usize = kani::any();
    let shift: usize = kani::any();
    let argument: Id = kani::any();
    let lifted = Edit::Lift(shift).variable(index, depth, |_, _| unreachable!());
    let replacement: Node = kani::any();
    let substituted = Edit::Substitute(argument).variable(index, depth, |term, amount| {
        assert_eq!((term, amount), (argument, depth));
        assert_eq!(index, depth);
        Ok(replacement)
    });
    let expected = index as u128 + if index < depth { 0 } else { shift as u128 };
    assert_eq!(lifted.ok(), usize::try_from(expected).ok().map(Node::Var));
    kani::cover!(expected > usize::MAX as u128);
    if index == depth {
        assert_eq!(substituted, Ok(replacement));
        kani::cover!(depth > 1);
    } else {
        assert_eq!(
            substituted,
            Ok(Node::Var(index - usize::from(index > depth)))
        );
        kani::cover!(index < depth);
        kani::cover!(index > depth);
    }
}
