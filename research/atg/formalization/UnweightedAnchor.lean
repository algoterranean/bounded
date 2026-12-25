import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

/-! G1022: exact coherent odd anchor for unweighted FLIP stability.
The complete bipartite anchor has two sides of 4*M+1 vertices, with 3*M+1
pure vertices and M ports per side. Port external fields are bounded by M.
This ordinary finite anchor proof is independent of any nonstandard model
or assumed uniformly aligned clone state. -/
open scoped BigOperators
namespace ATG.UnweightedAnchor

def Signs {α : Type*} (f : α → Int) : Prop := ∀ i, f i = -1 ∨ f i = 1

theorem sum_repr {α : Type*} (f : α → Int) (hs : Signs f) (t : Finset α) :
    ∃ k : Int, (∑ i ∈ t, f i) = (t.card : Int)-2*k := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨k,hk⟩ := ih
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha, hk]
    rcases hs a with h | h
    · refine ⟨k+1,?_⟩
      rw [h]; push_cast; omega
    · refine ⟨k,?_⟩
      rw [h]; push_cast; omega

theorem signed_sum_bounds {n : Nat} (f : Fin n → Int) (hs : Signs f) :
    -(n : Int) ≤ ∑ i, f i ∧ (∑ i, f i) ≤ (n : Int) := by
  classical
  have h : ∀ t : Finset (Fin n), -(t.card : Int) ≤ (∑ i ∈ t, f i) ∧
      (∑ i ∈ t, f i) ≤ (t.card : Int) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
      rcases hs a with hval | hval <;> rw [hval] <;> omega
  simpa using h Finset.univ

def sideTotal (m : Nat) (pure : Fin (3*m+1) → Int) (ports : Fin m → Int) : Int :=
  (∑ i, pure i)+(∑ j, ports j)

theorem total_odd_nonzero {m : Nat} {p : Fin (3*m+1) → Int} {r : Fin m → Int}
    (hp : Signs p) (hr : Signs r) :
    sideTotal m p r ≠ 0 := by
  obtain ⟨a,ha⟩ := sum_repr p hp Finset.univ
  obtain ⟨b,hb⟩ := sum_repr r hr Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at ha hb
  unfold sideTotal
  rw [ha,hb]
  omega

theorem pure_plus_margin {m : Nat} {p : Fin (3*m+1) → Int} {r : Fin m → Int}
    (hp : ∀ i, p i=1) (hr : Signs r) :
    2*(m:Int)+1 ≤ sideTotal m p r := by
  have hs : (∑ i, p i) = (3*m+1 : Nat) := by
    simp [hp]
  have hb := (signed_sum_bounds r hr).1
  unfold sideTotal
  rw [hs]
  omega

theorem pure_minus_margin {m : Nat} {p : Fin (3*m+1) → Int} {r : Fin m → Int}
    (hp : ∀ i, p i= -1) (hr : Signs r) :
    sideTotal m p r ≤ -(2*(m:Int)+1) := by
  have hs : (∑ i, p i) = -((3*m+1 : Nat) : Int) := by
    simp [hp]
  have hb := (signed_sum_bounds r hr).2
  unfold sideTotal
  rw [hs]
  omega

theorem forced_minus (s H : Int) (hs : s= -1 ∨ s=1) (hH : 0<H)
    (hstable : s*H≤0) : s= -1 := by
  rcases hs with hs|hs
  · exact hs
  · rw [hs,one_mul] at hstable;omega

theorem forced_plus (s H : Int) (hs : s= -1 ∨ s=1) (hH : H<0)
    (hstable : s*H≤0) : s=1 := by
  rcases hs with hs|hs
  · rw [hs,neg_one_mul] at hstable;omega
  · exact hs

/-- Each actual pure vertex sees the total of the opposite side, each actual
port additionally sees its own external field. All these local inequalities
are the true MaxCut FLIP conditions for a complete bipartite unweighted anchor. 
The conclusion forces coherent root orientation with no mixed stable states. -/
theorem coherent_anchor (m : Nat)
    (ap bp : Fin (3*m+1) → Int) (ar br ea eb : Fin m → Int)
    (sap : Signs ap) (sbp : Signs bp) (sar : Signs ar) (sbr : Signs br)
    (astable : ∀ i, ap i * sideTotal m bp br ≤ 0)
    (bstable : ∀ i, bp i * sideTotal m ap ar ≤ 0)
    (arstable : ∀ i, ar i * (sideTotal m bp br+ea i) ≤ 0)
    (brstable : ∀ i, br i * (sideTotal m ap ar+eb i) ≤ 0)
    (eab : ∀ i, -(m:Int) ≤ ea i ∧ ea i ≤ (m:Int))
    (ebb : ∀ i, -(m:Int) ≤ eb i ∧ eb i ≤ (m:Int)) :
    (∃ a : Int, (a= -1 ∨ a=1) ∧
      (∀ i,ap i=a) ∧ (∀ i,ar i=a) ∧
      (∀ i,bp i= -a) ∧ (∀ i,br i= -a)) := by
  have hn := total_odd_nonzero sbp sbr
  by_cases hp : 0 < sideTotal m bp br
  · have hap : ∀ i, ap i= -1 := fun i => forced_minus _ _ (sap i) hp (astable i)
    have ham := pure_minus_margin hap sar
    have hbp : ∀ i, bp i=1 := fun i => forced_plus _ _ (sbp i) (by omega) (bstable i)
    have hbm := pure_plus_margin hbp sbr
    have har : ∀ i, ar i= -1 := by
      intro i
      exact forced_minus _ _ (sar i) (by have he := (eab i).1; omega) (arstable i)
    have hbr : ∀ i, br i=1 := by
      intro i
      exact forced_plus _ _ (sbr i) (by have he := (ebb i).2; omega) (brstable i)
    exact ⟨-1,Or.inl rfl,hap,har,by simpa using hbp,by simpa using hbr⟩
  · have hneg : sideTotal m bp br < 0 := by omega
    have hap : ∀ i, ap i=1 := fun i => forced_plus _ _ (sap i) hneg (astable i)
    have ham := pure_plus_margin hap sar
    have hbp : ∀ i, bp i= -1 := fun i => forced_minus _ _ (sbp i) (by omega) (bstable i)
    have hbm := pure_minus_margin hbp sbr
    have har : ∀ i, ar i=1 := by
      intro i
      exact forced_plus _ _ (sar i) (by have he := (eab i).2; omega) (arstable i)
    have hbr : ∀ i, br i= -1 := by
      intro i
      exact forced_minus _ _ (sbr i) (by have he := (ebb i).1; omega) (brstable i)
    exact ⟨1,Or.inr rfl,hap,har,by simpa using hbp,by simpa using hbr⟩

#print axioms sum_repr
#print axioms signed_sum_bounds
#print axioms total_odd_nonzero
#print axioms pure_plus_margin
#print axioms pure_minus_margin
#print axioms forced_minus
#print axioms forced_plus
#print axioms coherent_anchor
end ATG.UnweightedAnchor
