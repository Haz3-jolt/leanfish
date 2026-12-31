pub fn bindings<'a, Name: Copy, Value: 'a>(
    params: &'a [Name],
    arguments: impl ExactSizeIterator<Item = Value> + 'a,
) -> Option<impl Iterator<Item = (Name, Value)> + 'a> {
    (params.len() == arguments.len()).then(|| params.iter().copied().zip(arguments))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn exact_simultaneous_bindings() {
    let names: [u32; 4] = kani::any();
    let actuals: [u32; 4] = kani::any();
    let count: usize = kani::any();
    let arity: usize = kani::any();
    kani::assume(count <= names.len() && arity <= actuals.len());
    let result = bindings(&names[..count], actuals[..arity].iter().copied());
    if count != arity {
        kani::cover!(count == 0 && arity > 0);
        kani::cover!(count > arity);
        assert!(result.is_none());
        return;
    }
    let mut pairs = result.unwrap();
    for index in 0..count {
        assert_eq!(pairs.next(), Some((names[index], actuals[index])));
    }
    assert_eq!(pairs.next(), None);
    kani::cover!(
        count == 2 && names[0] != names[1] && actuals[0] == names[1] && actuals[1] == names[0]
    );
}
