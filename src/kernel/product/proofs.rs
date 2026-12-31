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
    let result = function.application(argument, actual, |ty, domain| {
        (ty == domain).then_some(()).ok_or(CONVERSION)
    });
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
    let first: Id = kani::any();
    let second: Id = kani::any();
    let mut calls = 0;
    let (left, right) = match node {
        Node::Pi(left, right) | Node::Lam(left, right) | Node::App(left, right) => (left, right),
        Node::Let(ty, value, body) => {
            let third: Id = kani::any();
            let result = node.map_children(depth, |child, cutoff| {
                let expected = [(ty, depth), (value, depth), (body, depth + 1)];
                assert_eq!((child, cutoff), expected[calls]);
                let replacement = [first, second, third][calls];
                calls += 1;
                Ok(replacement)
            });
            assert_eq!(calls, 3);
            assert_eq!(result, Ok(Node::Let(first, second, third)));
            kani::cover!(body == value && third != second);
            return;
        }
        Node::Proj(owner, index, receiver) => {
            let result = node.map_children(depth, |child, cutoff| {
                assert_eq!((child, cutoff), (receiver, depth));
                calls += 1;
                Ok(first)
            });
            assert_eq!(calls, 1);
            assert_eq!(result, Ok(Node::Proj(owner, index, first)));
            kani::cover!(index == usize::MAX);
            return;
        }
        Node::Sort(_) | Node::Var(_) | Node::Const(..) => return,
    };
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
fn variable_lift() {
    let index: usize = kani::any();
    let depth: usize = kani::any();
    let shift: usize = kani::any();
    let lifted = Edit::Lift(shift).variable(index, depth, |_, _| unreachable!());
    if index < depth {
        assert_eq!(lifted, Ok(Node::Var(index)));
    } else {
        let expected = index as u128 + shift as u128;
        if expected > usize::MAX as u128 {
            assert!(matches!(lifted, Err(Unsupported(_))));
            kani::cover!(true);
        } else {
            assert_eq!(lifted, Ok(Node::Var(expected as usize)));
        }
    }
}

fn check_replacement(argument: Id, depth: usize, replacement: Node) {
    let mut called = false;
    let substituted = Edit::Substitute(argument).variable(depth, depth, |term, amount| {
        called = true;
        assert_eq!((term, amount), (argument, depth));
        Ok(replacement)
    });
    assert!(called);
    assert_eq!(substituted, Ok(replacement));
}

#[kani::proof]
fn variable_edits() {
    let index: usize = kani::any();
    let depth: usize = kani::any();
    let argument: Id = kani::any();
    if index == depth {
        let first = kani::any();
        let second = kani::any();
        let third = kani::any();
        let name = NameId(kani::any());
        check_replacement(argument, depth, Node::Sort(first));
        check_replacement(argument, depth, Node::Var(first));
        check_replacement(argument, depth, Node::Pi(first, second));
        check_replacement(argument, depth, Node::Lam(first, second));
        check_replacement(argument, depth, Node::App(first, second));
        check_replacement(argument, depth, Node::Const(name, first));
        check_replacement(argument, depth, Node::Let(first, second, third));
        check_replacement(argument, depth, Node::Proj(name, first, second));
        kani::cover!(depth > 1);
    } else {
        let substituted = Edit::Substitute(argument).variable(index, depth, |_, _| unreachable!());
        if index < depth {
            assert_eq!(substituted, Ok(Node::Var(index)));
            kani::cover!(true);
        } else {
            assert_eq!(substituted, Ok(Node::Var(index - 1)));
            kani::cover!(true);
        }
    }
}
