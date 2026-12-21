import Mathlib

namespace Detection

structure Rectangle where
  alice : Nat
  bob : Nat
  aliceValue : Nat
  bobValue : Nat
  weight : Nat
  deriving DecidableEq, Repr

structure Certificate where
  cols : List Nat
  total : Nat
  terms : List Rectangle
  deriving DecidableEq, Repr

def bit (m i : Nat) : Bool := m.testBit i

def entry (cols : List Nat) (x y : Nat) : Bool := bit (cols[y]?.getD 0 * 2) x

def compatible (cols : List Nat) (r : Rectangle) : Bool :=
  (List.range 5).all fun x => (List.range 6).all fun y =>
    !(bit r.alice x && bit r.bob y) || (bit r.aliceValue x != bit r.bobValue y) == entry cols x y

def weightSum (rs : List Rectangle) (test : Rectangle → Bool) : Nat :=
  (rs.map fun r => if test r then r.weight else 0).sum

def valid (c : Certificate) : Bool :=
  c.total > 0 && c.cols.length == 6 && c.cols.all (· < 16) &&
    weightSum c.terms (fun _ => true) == c.total &&
    c.terms.all (compatible c.cols) &&
    (List.range 5).all (fun x => 30 * weightSum c.terms (fun r => bit r.alice x) == 13 * c.total) &&
    (List.range 6).all (fun y => 30 * weightSum c.terms (fun r => bit r.bob y) == 13 * c.total) &&
    (List.range 5).all (fun x => (List.range 6).all (fun y =>
      900 * weightSum c.terms (fun r => bit r.alice x && bit r.bob y) == 169 * c.total))

end Detection
