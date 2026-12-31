pub fn telescope<Id: Copy>(mut head: Id, body: impl Fn(Id) -> Option<Id>) -> (u64, Id) {
    let mut count = 0;
    while let Some(next) = body(head) {
        count += 1;
        head = next;
    }
    (count, head)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn counts_leading_products() {
    let links: [Option<usize>; 6] = kani::any();
    let mut lengths = [0u64; 6];
    let mut ends = [0usize; 6];
    for index in 0..links.len() {
        if let Some(body) = links[index] {
            kani::assume(body < index);
            lengths[index] = lengths[body] + 1;
            ends[index] = ends[body];
        } else {
            ends[index] = index;
        }
    }
    let start: usize = kani::any();
    kani::assume(start < links.len());
    let result = telescope(start, |index| links[index]);
    kani::cover!(result == (5, 0));
    kani::cover!(result == (0, 5));
    assert_eq!(result, (lengths[start], ends[start]));
}
