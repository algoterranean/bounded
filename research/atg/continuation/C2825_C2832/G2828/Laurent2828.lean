import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace ATG.Laurent2828
variable {V E R : Type*} [CommRing R]

def grad (tail head:E→V)(s:V→R)(e:E):R := s (tail e)-s (head e)

theorem grad_add (tail head:E→V)(s t:V→R)(e:E):
    grad tail head (fun v=>s v+t v) e =
      grad tail head s e+grad tail head t e := by
  simp only [grad,sub_eq_add_neg,neg_add]
  abel

theorem grad_cancel (tail head:E→V)(a b c:E→R)(s t:V→R)
    (hs:∀e,grad tail head s e=a e-b e)
    (ht:∀e,grad tail head t e=b e-c e):
    ∀e,grad tail head (fun v=>s v+t v) e=a e-c e := by
  intro e
  rw [grad_add,hs,ht]
  abel

def phase [Fintype V](c s:V→R):R := ∑ v,c v*s v

theorem phase_add [Fintype V] (c s t:V→R):
    phase c (fun v=>s v+t v)=phase c s+phase c t := by
  simp [phase,mul_add,Finset.sum_add_distrib]

def supp [Fintype V] [DecidableEq R] (s:V→R):Finset V :=
  Finset.univ.filter fun v=>s v≠0

theorem support_add [Fintype V] [DecidableEq V] [DecidableEq R] (s t:V→R):
    (supp (fun v=>s v+t v)).card ≤ (supp s).card+(supp t).card := by
  have h : supp (fun v=>s v+t v) ⊆ supp s ∪ supp t := by
    intro v hv
    simp [supp] at hv ⊢
    by_cases hs:s v=0
    · right; intro ht;exact hv (by simp [hs,ht])
    · exact Or.inl hs
  exact le_trans (Finset.card_le_card h) (Finset.card_union_le _ _)

/-- Arithmetic support threshold: inverse edge expansion B.
    Difference of raw monomials of degree d has normalized support ≤2d;
    addition of the two small witnesses stays below half the vertices. -/
theorem transitive_threshold (N B d u v e f:Nat)
    (h:8*d*B<N)(he:e≤2*d)(hf:f≤2*d)
    (hu:u≤e*B)(hv:v≤f*B): 2*(u+v)<N := by
  have h1 := Nat.mul_le_mul_right B he
  have h2 := Nat.mul_le_mul_right B hf
  calc
    2*(u+v) ≤ 8*d*B := by
      have hh : u+v ≤ (2*d)*B+(2*d)*B := Nat.add_le_add (hu.trans h1) (hv.trans h2)
      calc
        2*(u+v) ≤ 2*((2*d)*B+(2*d)*B) := Nat.mul_le_mul_left _ hh
        _ = 8*d*B := by ring
    _ < N := h

inductive Walk (adj : V→V→Prop) : V→V→Prop
  | nil v : Walk adj v v
  | snoc {a b c} : Walk adj a b → adj b c → Walk adj a c

theorem constant_walk (adj:V→V→Prop)(s:V→R)
    (h:∀a b,adj a b→s a=s b){a b:V}(hw:Walk adj a b):s a=s b := by
  induction hw with
  | nil=>rfl
  | snoc _ he ih=>exact ih.trans (h _ _ he)

theorem zero_phase_connected [Fintype V] (adj:V→V→Prop)(s c:V→R)
    (hconn:∀a b,Walk adj a b)(h:∀a b,adj a b→s a=s b)
    (v:V)(hz:s v=0):phase c s=0 := by
  have hs:∀a,s a=0:=fun a=>(constant_walk adj s h (hconn a v)).trans hz
  simp [phase,hs]

#print axioms grad_add
#print axioms grad_cancel
#print axioms phase_add
#print axioms support_add
#print axioms transitive_threshold
#print axioms constant_walk
#print axioms zero_phase_connected
end ATG.Laurent2828
