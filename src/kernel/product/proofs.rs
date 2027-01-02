use super::*;

#[kani::proof]
#[kani::unwind(3)]
fn formation() {
    let domain: Node = kani::any();
    let body: Node = kani::any();
    let term: Id = kani::any();
    let outer: Id = kani::any();
    let mut context = Vec::with_capacity(2);
    context.push(outer);
    let bound = domain.bind_domain(term, &mut context);
    assert_eq!(context[0], outer);
    if let Node::Sort(level) = domain {
        assert_eq!(bound, Ok(level));
        assert_eq!(context.len(), 2);
        assert_eq!(context[1], term);
        kani::cover!(term != level && term != outer);
    } else {
        assert_eq!(context.len(), 1);
        assert!(bound.is_err());
        if matches!(domain, Node::App(..)) {
            assert!(matches!(bound, Err(Unsupported(_))));
            kani::cover!(true);
        }
    }
    let result = bound.and_then(|level| {
        body.product_sort(&[level], |domains, right| {
            assert_eq!(domains.len(), 1);
            assert_eq!(domains[0], level);
            Ok(if right == 0 { 0 } else { domains[0].max(right) })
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
fn let_lookup() {
    let rows: [Id; 8] = kani::any();
    let slot: usize = kani::any();
    let depth: usize = kani::any();
    kani::assume(slot < depth && depth <= rows.len());
    let index = depth - slot - 1;
    let (annotation, shift) = binding(&rows[..depth], index).unwrap();
    assert_eq!(annotation, rows[slot]);
    assert_eq!(depth - shift, slot);
    let value: usize = kani::any();
    kani::assume(value < slot);
    let lifted = Edit::Lift(shift).variable(value, 0, |_, _| unreachable!());
    let original = binding(&rows[..slot], value).unwrap().0;
    let Ok(Node::Var(variable)) = lifted else {
        unreachable!()
    };
    assert_eq!(depth - variable, slot - value);
    assert_eq!(binding(&rows[..depth], variable).unwrap().0, original);
    kani::cover!(depth == 8 && index > 0 && original != annotation);
}

#[kani::proof]
fn nested_zeta() {
    let depth = usize::from(kani::any::<u8>());
    let index = usize::from(kani::any::<u8>());
    let outer = usize::from(kani::any::<u8>());
    let inner = usize::from(kani::any::<u8>());
    let substitute = |variable, value| {
        Edit::Substitute(&[value]).variable(variable, depth, |stored, amount| {
            Edit::Lift(amount).variable(stored, 0, |_, _| unreachable!())
        })
    };
    let result = substitute(index, inner).and_then(|term| match term {
        Node::Var(variable) => substitute(variable, outer),
        _ => unreachable!(),
    });
    let expected = if index < depth {
        index
    } else if index == depth && inner != 0 {
        depth + inner - 1
    } else if index <= depth + 1 {
        depth + outer
    } else {
        index - 2
    };
    assert_eq!(result, Ok(Node::Var(expected)));
    kani::cover!(index == depth && depth > 0 && inner == 0);
    kani::cover!(index == depth && inner > 1);
    kani::cover!(index == depth + 1);
    kani::cover!(index > depth + 1);
}

#[kani::proof]
#[kani::unwind(3)]
fn application() {
    let function: Node = kani::any();
    let argument: Id = kani::any();
    let actual: Id = kani::any();
    let convertible: bool = kani::any();
    let expected: Id = kani::any();
    let previous: Id = kani::any();
    let mut arguments = Vec::with_capacity(2);
    arguments.push(previous);
    let result = function.application(argument, actual, &mut arguments, |left, right, prefix| {
        assert_eq!(left, actual);
        assert!(matches!(function, Node::Pi(domain, _) if domain == right));
        assert_eq!(prefix.len(), 1);
        assert_eq!(prefix[0], previous);
        (left == expected || convertible)
            .then_some(())
            .ok_or(CONVERSION)
    });
    assert_eq!(arguments[0], previous);
    match function {
        Node::Pi(domain, body) if convertible || expected == actual => {
            assert_eq!(result, Ok(body));
            assert_eq!(arguments.len(), 2);
            assert_eq!(arguments[1], argument);
            kani::cover!(argument != actual);
            kani::cover!(domain != actual && expected != actual && convertible);
        }
        _ => {
            assert!(result.is_err());
            assert_eq!(arguments.len(), 1);
            kani::cover!(matches!(function, Node::Pi(..)));
        }
    }
}

#[kani::proof]
fn binder_cutoffs() {
    let depth: usize = kani::any();
    kani::assume(depth < DEPTH);
    let left: Id = kani::any();
    let right: Id = kani::any();
    let first: Id = kani::any();
    let second: Id = kani::any();
    let binary = |node: Node, second_depth| {
        let bound = |child| if child == left { first } else { second };
        assert_eq!(
            node.loose(bound) <= depth,
            bound(left) <= depth && bound(right) <= second_depth
        );
        let mut calls = 0;
        let result = node.map_children(depth, |child, cutoff| {
            calls += 1;
            if calls == 1 {
                assert_eq!((child, cutoff), (left, depth));
                Ok(first)
            } else {
                assert_eq!((child, cutoff), (right, second_depth));
                Ok(second)
            }
        });
        assert_eq!(calls, 2);
        result.unwrap()
    };
    let product = binary(Node::Pi(left, right), depth + 1);
    let lambda = binary(Node::Lam(left, right), depth + 1);
    let application = binary(Node::App(left, right), depth);
    assert_eq!(product, Node::Pi(first, second));
    assert_eq!(lambda, Node::Lam(first, second));
    assert_eq!(application, Node::App(first, second));
    let leaf = |node: Node| assert_eq!(node.map_children(depth, |_, _| Err(LIMIT)), Ok(node));
    let literal = Node::Nat(kani::any());
    leaf(literal);
    assert_eq!(literal.loose(|_| unreachable!()), 0);
    let text = Node::Literal(kani::any());
    leaf(text);
    assert_eq!(text.loose(|_| unreachable!()), 0);
    leaf(Node::Sort(left));
    leaf(Node::Var(left));
    leaf(Node::Const(kani::any(), right));
    leaf(Node::Definition(kani::any(), right));
    leaf(Node::Alias(kani::any(), left));
    kani::cover!(left == right && first != second && matches!(product, Node::Pi(..)));
    kani::cover!(depth == DEPTH - 1 && matches!(lambda, Node::Lam(..)));
    kani::cover!(matches!(application, Node::App(..)));
    kani::cover!(right == usize::MAX);
}

#[kani::proof]
fn let_and_projection_cutoffs() {
    let depth: usize = kani::any();
    kani::assume(depth < DEPTH);
    let owner: NameId = kani::any();
    let index: usize = kani::any();
    let receiver: Id = kani::any();
    let replacement: Id = kani::any();
    let projection = Node::Proj(owner, index, receiver);
    let mut calls = 0;
    assert_eq!(projection.loose(|child| child), receiver);
    let result = projection.map_children(depth, |child, cutoff| {
        assert_eq!((child, cutoff), (receiver, depth));
        calls += 1;
        Ok(replacement)
    });
    assert_eq!(calls, 1);
    assert_eq!(result, Ok(Node::Proj(owner, index, replacement)));
    kani::cover!(index == usize::MAX);
    let children: [Id; 3] = kani::any();
    let outputs: [Id; 3] = kani::any();
    let binding = Node::Let(children[0], children[1], children[2]);
    assert_eq!(
        binding.loose(|child| child) <= depth,
        children[0] <= depth && children[1] <= depth && children[2] <= depth + 1
    );
    let mut next = 0;
    let result = binding.map_children(depth, |child, cutoff| {
        assert_eq!(child, children[next]);
        assert_eq!(cutoff, depth + usize::from(next == 2));
        let output = outputs[next];
        next += 1;
        Ok(output)
    });
    assert_eq!(next, 3);
    assert_eq!(result, Ok(Node::Let(outputs[0], outputs[1], outputs[2])));
    kani::cover!(children[1] == children[2] && outputs[1] != outputs[2]);
    kani::cover!(depth == DEPTH - 1);
}

#[kani::proof]
fn projection_selection() {
    let owner: NameId = kani::any();
    let family: NameId = kani::any();
    let head: NameId = kani::any();
    let parameters: usize = kani::any();
    let arguments: usize = kani::any();
    let fields: usize = kani::any();
    let index: usize = kani::any();
    let selected =
        crate::term::projection_field(owner, family, head, parameters, arguments, fields, index);
    assert_eq!(
        selected.is_ok(),
        owner == family && family == head && parameters == arguments && index < fields
    );
    kani::cover!(selected.is_ok() && parameters == 3 && index == 0);
    kani::cover!(selected.is_err() && index == usize::MAX);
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
    let substituted = Edit::Substitute(&[argument]).variable(depth, depth, |term, amount| {
        called = true;
        assert_eq!((term, amount), (argument, depth));
        Ok(replacement)
    });
    assert!(called);
    assert_eq!(substituted, Ok(replacement));
}

#[kani::proof]
fn spine_edits() {
    let index: usize = kani::any();
    let depth: usize = kani::any();
    let argument: Id = kani::any();
    let earlier: Id = kani::any();
    let arguments = [earlier, argument];
    let edit = Edit::Substitute(&arguments);
    let replace = |term, amount| Ok(Node::App(term, amount));
    assert_eq!(
        edit.variable(depth, depth, replace),
        Ok(Node::App(argument, depth))
    );
    if let Some(next) = depth.checked_add(1) {
        assert_eq!(
            edit.variable(next, depth, replace),
            Ok(Node::App(earlier, depth))
        );
        kani::cover!(earlier != argument && next == usize::MAX);
    }
    if index < depth {
        assert_eq!(edit.variable(index, depth, replace), Ok(Node::Var(index)));
    } else if index - depth >= 2 {
        assert_eq!(
            edit.variable(index, depth, replace),
            Ok(Node::Var(index - 2))
        );
    }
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
        check_replacement(argument, depth, Node::Definition(name, first));
        check_replacement(argument, depth, Node::Alias(name, first));
        check_replacement(argument, depth, Node::Let(first, second, third));
        check_replacement(argument, depth, Node::Proj(name, first, second));
        kani::cover!(depth > 1);
    } else {
        let substituted =
            Edit::Substitute(&[argument]).variable(index, depth, |_, _| unreachable!());
        if index < depth {
            assert_eq!(substituted, Ok(Node::Var(index)));
            kani::cover!(true);
        } else {
            assert_eq!(substituted, Ok(Node::Var(index - 1)));
            kani::cover!(true);
        }
    }
}

#[kani::proof]
fn aligned_binders() {
    let pi: u32 = kani::any();
    let lam: u32 = kani::any();
    let node: Node = kani::any();
    let result = aligned_domain(
        crate::term::model_expr_id(pi),
        crate::term::model_expr_id(lam),
        node,
    );
    assert_eq!(result.is_some(), pi == lam && matches!(node, Node::Pi(..)));
    if let Some((domain, body)) = result {
        assert_eq!(node, Node::Pi(domain, body));
        kani::cover!(domain != body);
    }
    kani::cover!(pi != lam && matches!(node, Node::Pi(..)));
}
