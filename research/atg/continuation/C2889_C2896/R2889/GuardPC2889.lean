import Std
namespace R2889
-- Local four-variable squarefree coefficient vectors over F2.
-- Only disjoint-variable products are used in the displayed
-- guarded parity identity. Genuine ordinary exponent records
-- and disjointness are independently checked by pc_seed.py.
abbrev Poly := List Nat
def toggle (m : Nat) (p : Poly) : Poly :=
  if m∈p then p.erase m else m::p
def plus (p q : Poly) : Poly := q.foldl (fun a m=>toggle m a) p
def times (p q : Poly) : Poly :=
  ((p.flatMap fun a=>q.map fun b=>a ||| b)).foldl (fun a m=>toggle m a) []
def one : Poly := [0]
def z : Poly := [1]
def a : Poly := [2]
def b : Poly := [4]
def c : Poly := [8]
def inv (p : Poly) := plus one p
def term (p q r : Poly) := times z (times p (times q r))
def odd :=
  plus (plus (term a (inv b) (inv c)) (term (inv a) b (inv c)))
       (plus (term (inv a) (inv b) c) (term a b c))
def even :=
  plus (plus (term (inv a) (inv b) (inv c)) (term a b (inv c)))
       (plus (term a (inv b) c) (term (inv a) b c))
def coeff (p : Poly) (m : Fin 16) : Bool := decide (m.val∈p)
theorem odd_local_coeff :
    ∀ m : Fin 16,coeff odd m=coeff (plus (plus (times z a) (times z b)) (times z c)) m := by decide
theorem even_local_coeff :
    ∀ m : Fin 16,coeff even m=coeff (plus z (plus (plus (times z a) (times z b)) (times z c))) m := by decide

-- Every edge occurrence is incident twice; its contribution
-- cancels under F2 addition. This is the scalar pairing core.
def parity (l : List Bool) : Bool := l.foldl (fun s b=>s != b) false
def pair (l : List Bool) : List Bool := l.flatMap (fun b=>[b,b])
theorem fold_pair (init : Bool) (l : List Bool) :
    (pair l).foldl (fun s b=>s != b) init=init := by
  induction l generalizing init with
  | nil => rfl
  | cons t ts ih =>
    simp [pair] at ih
    cases t <;> cases init <;> simp [pair,ih]
theorem incidence_cancel (l : List Bool) : parity (pair l)=false :=
  fold_pair false l

-- A side proof returned by a sound interpolator excludes its projected
-- bit. If a satisfying assignment exists, the opposite bit is forced.
theorem bad_side {A : Bool→Prop} (bad : Bool)
    (h : ¬ A bad) (v : Bool) (hv : A v) : v = !bad := by
  cases bad <;> cases v <;> simp_all
#print axioms odd_local_coeff
#print axioms even_local_coeff
#print axioms fold_pair
#print axioms incidence_cancel
#print axioms bad_side
end R2889
