use std::{env, fs, io, io::Read, path::Path, process};

fn main() {
    let steps = env::var("BENCH_TEST_STEPS").unwrap();
    let script = fs::read_to_string(&steps).unwrap();
    let (step, rest) = script.split_once('\n').unwrap();
    let mut fields = step.split_whitespace();
    let mut args = env::args();
    let executable = args.next().unwrap();
    assert_eq!(args.next(), None);
    assert_eq!(
        Path::new(&executable).file_name().unwrap(),
        fields.next().unwrap()
    );
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input).unwrap();
    let expected = Path::new(&steps).with_file_name(fields.next().unwrap());
    assert!(input == fs::read(expected).unwrap());
    fs::write(steps, rest).unwrap();
    match fields.next().unwrap() {
        "crash" => process::abort(),
        status => process::exit(status.parse().unwrap()),
    }
}
