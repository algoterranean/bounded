import Mathlib.Tactic.Ring
namespace ATG.Parity2892

def bitR {R : Type*} [Ring R] (b : Bool) : R := if b then 1 else 0
def fals {R : Type*} [Ring R] (b : Bool) (z : R) : R := if b then z else 1-z
def ng {R : Type*} [Ring R] (a b c : Bool) (x y z : R) : R :=
  1-fals a x*fals b y*fals c z
def row {R : Type*} [CommRing R] (c : Bool) (x y z : R) : R :=
  if c then
    ng false false false x y z * ng false true true x y z *
    ng true false true x y z * ng true true false x y z
  else
    ng true false false x y z * ng false true false x y z *
    ng false false true x y z * ng true true true x y z

-- Two fixed field coordinates, one Boolean residual. Pair of weights only.
def w2 {R : Type*} [CommRing R] (c b : Bool) (x y : R) : R :=
  if c ^^ b then (1-(1-x)*(1-y))*(1-x*y)
  else (1-x*(1-y))*(1-(1-x)*y)

def w1 {R : Type*} [CommRing R] (c b : Bool) (x : R) : R :=
  if c ^^ b then x else 1-x

def w0 {R : Type*} [Ring R] (c b : Bool) : R := bitR (c == b)

theorem initial_row {R : Type*} [CommRing R] (c a b d : Bool) :
    row c (bitR a) (bitR b) (bitR d) = (w0 c (a ^^ b ^^ d):R) := by
  cases c <;> cases a <;> cases b <;> cases d <;> simp [row,ng,fals,bitR,w0,Bool.xor]

theorem one_fixed {R : Type*} [CommRing R] (c b d : Bool) (x : R) :
    row c x (bitR b) (bitR d) = w1 c (b ^^ d) x := by
  cases c <;> cases b <;> cases d <;> simp [row,ng,fals,bitR,w1,Bool.xor]

theorem two_fixed {R : Type*} [CommRing R] (c d : Bool) (x y : R) :
    row c x y (bitR d) = w2 c d x y := by
  cases c <;> cases d <;> simp [row,ng,fals,bitR,w2,Bool.xor] <;> ring

theorem swap01 {R : Type*} [CommRing R] (c a b : Bool) :
    w1 c b (bitR a:R) = w0 c (a ^^ b) := by
  cases c <;> cases a <;> cases b <;> simp [w0,w1,bitR,Bool.xor]

theorem swap12 {R : Type*} [CommRing R] (c a b : Bool) (x : R) :
    w2 c b x (bitR a) = w1 c (a ^^ b) x := by
  cases c <;> cases a <;> cases b <;> simp [w2,w1,bitR,Bool.xor] <;> ring

theorem swap23 {R : Type*} [CommRing R] (c a : Bool) (x y : R) :
    row c x y (bitR a) = w2 c a x y := two_fixed c a x y

-- Reordering incidences within a vertex is free (same set of invalid triples).
theorem row_swap12 {R : Type*} [CommRing R] (c : Bool) (x y z : R) :
    row c x y z = row c y x z := by
  cases c <;> simp [row,ng,fals] <;> ring

theorem row_swap23 {R : Type*} [CommRing R] (c : Bool) (x y z : R) :
    row c x y z = row c x z y := by
  cases c <;> simp [row,ng,fals] <;> ring

-- Rooted tree leaf step, unique bit fixed by leaf charge, parent residual.
theorem leaf_step (leaf parent other x : Bool) :
    (x=leaf ∧ (x ^^ other)=parent) ↔
    (x=leaf ∧ other=(parent ^^ leaf)) := by
  cases leaf <;> cases parent <;> cases other <;> cases x <;> decide

#print axioms initial_row
#print axioms one_fixed
#print axioms two_fixed
#print axioms swap01
#print axioms swap12
#print axioms swap23
#print axioms row_swap12
#print axioms row_swap23
#print axioms leaf_step
end ATG.Parity2892
