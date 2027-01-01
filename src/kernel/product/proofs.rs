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
fn application() {
    let function: Node = kani::any();
    let argument: Id = kani::any();
    let actual: Id = kani::any();
    let convertible: bool = kani::any();
    let result = function.application(argument, actual, |left, right| {
        assert_eq!(left, actual);
        assert!(matches!(function, Node::Pi(domain, _) if domain == right));
        convertible.then_some(()).ok_or(CONVERSION)
    });
    match function {
        Node::Pi(domain, body) if convertible || domain == actual => {
            assert_eq!(result, Ok((body, Edit::Substitute(argument))));
            kani::cover!(argument != actual);
            kani::cover!(domain != actual && convertible);
        }
        _ => {
            assert!(result.is_err());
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
    leaf(Node::Sort(left));
    leaf(Node::Var(left));
    leaf(Node::Const(kani::any(), right));
    leaf(Node::Definition(kani::any(), right));
    leaf(Node::Alias(left));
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
    let projection = Node::Proj(owner, index, receiver);
    assert_eq!(projection.loose(|child| child), receiver);
    let result = projection.map_children(depth, |child, cutoff| {
        assert_eq!((child, cutoff), (receiver, depth));
        Ok(cutoff)
    });
    assert_eq!(result, Ok(Node::Proj(owner, index, depth)));
    let children: [Id; 3] = kani::any();
    let binding = Node::Let(children[0], children[1], children[2]);
    assert_eq!(
        binding.loose(|child| child) <= depth,
        children[0] <= depth && children[1] <= depth && children[2] <= depth + 1
    );
    let mut next = 0;
    let result = binding.map_children(depth, |child, cutoff| {
        assert_eq!(child, children[next]);
        next += 1;
        Ok(cutoff)
    });
    assert_eq!(next, 3);
    assert_eq!(result, Ok(Node::Let(depth, depth, depth + 1)));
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
fn variable_edits() {
    let index: usize = kani::any();
    let depth: usize = kani::any();
    let shift: usize = kani::any();
    let argument: Id = kani::any();
    let lifted = Edit::Lift(shift).variable(index, depth, |_, _| unreachable!());
    let expected = index as u128 + if index < depth { 0 } else { shift as u128 };
    assert_eq!(lifted.ok(), usize::try_from(expected).ok().map(Node::Var));
    kani::cover!(expected > usize::MAX as u128);
    let verify = |replacement| {
        let mut replaced = false;
        let substituted = Edit::Substitute(argument).variable(index, depth, |term, amount| {
            assert_eq!((term, amount), (argument, depth));
            replaced = true;
            Ok(replacement)
        });
        assert_eq!(replaced, index == depth);
        if index == depth {
            assert_eq!(substituted, Ok(replacement));
        } else {
            assert_eq!(
                substituted,
                Ok(Node::Var(index - usize::from(index > depth)))
            );
        }
    };
    let first = kani::any();
    let second = kani::any();
    let name: u32 = kani::any();
    verify(Node::Sort(first));
    verify(Node::Var(first));
    verify(Node::Const(name, first));
    verify(Node::Definition(name, first));
    verify(Node::Alias(first));
    verify(Node::Pi(first, second));
    verify(Node::Lam(first, second));
    verify(Node::App(first, second));
    verify(Node::Let(first, second, kani::any()));
    verify(Node::Proj(NameId(name), first, second));
    kani::cover!(index == depth && depth > 1);
    kani::cover!(index < depth);
    kani::cover!(index > depth);
}
