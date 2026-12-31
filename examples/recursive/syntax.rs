#[path = "../../src/export/recursive/field.rs"]
pub mod field;
#[path = "../../src/export/recursive/schema.rs"]
pub mod schema;

pub use schema::Term;
type Name = usize;
type Universe = usize;

#[derive(Debug)]
pub enum Node {
    Sort(usize),
    Var(usize),
    Const(usize, Vec<usize>),
    Pi(usize, usize),
    Lam(usize, usize),
    App(usize, usize),
}
