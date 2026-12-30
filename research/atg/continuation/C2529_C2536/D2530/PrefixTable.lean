import Std
namespace PrefixTable

/-- Retaining any subset of the forms on either side cannot enlarge
    the actual linear separator (set inclusion lemma, separate from rank). -/
theorem restricted_interface {V : Type} (U O U' O' : V→Prop)
    (hu : ∀ v,U' v→U v) (ho : ∀ v,O' v→O v) :
    ∀ v,(U' v ∧ O' v)→(U v ∧ O v) :=
  fun v h => ⟨hu v h.1,ho v h.2⟩

/-- A consistent positive child-state pair contributes positively to
    parent count. The parent zero case must exclude a child. -/
theorem zero_parent_pair (a b t : Nat) (h : a*b ≤ t) (hz : t=0) :
    a=0 ∨ b=0 := by
  rw [hz] at h
  exact Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)

inductive T where
  | leaf : Nat→T
  | fork : T→T→T
deriving DecidableEq

def good {W : Type} (P : Nat→W→Prop) (w : W) : T→Prop
  | .leaf i => P i w
  | .fork l r => good P w l∧good P w r

/-- Soundness of the table-to-exclusion recurrence on actual witness
    assignments: every zero state is locally excluded or implies one
    child zero. No actual satisfying witness can induce a zero state. -/
theorem zero_exclusion {W : Type} (P : Nat→W→Prop)
    (zero : T→W→Prop)
    (leaf : ∀ i w,zero (.leaf i) w→¬P i w)
    (fork : ∀ l r w,zero (.fork l r) w→zero l w∨zero r w) :
    ∀ t w,zero t w→¬good P w t := by
  intro t
  induction t with
  | leaf i =>
      exact leaf i
  | fork l r il ir =>
      intro w hz hg
      rcases fork l r w hz with hl|hr
      · exact il w hl hg.1
      · exact ir w hr hg.2

/-- The shared prefix's negative proof is a valid consequence for any
    longer prefix: the actual conjunction retains each row. -/
theorem prefix_negative {W : Type} (P : Nat→W→Prop)
    (i j : Nat) (hij:i≤j)
    (h : ¬∃ w,∀ k,k≤i→P k w) :
    ¬∃ w,∀ k,k≤j→P k w := by
  rintro ⟨w,hw⟩
  exact h ⟨w,fun k hk=>hw k (Nat.le_trans hk hij)⟩

/-- Individual independent row impossibility implies packed-prefix
    impossibility, even when other rows have witnesses. -/
theorem failed_row {W : Type} (P : Nat→W→Prop) (i j : Nat)
    (hij:i≤j) (h : ¬∃ w,P i w) :
    ¬∃ w : Nat→W,∀ k,k≤j→P k (w k) := by
  rintro ⟨w,hw⟩
  exact h ⟨w i,hw i hij⟩

/-- Binary case elimination: checked exclusions under both values of a
    Boolean extension wire imply exclusion without that wire. -/
theorem bit_eliminate {W : Type} (P : W→Prop) (bit : W→Bool)
    (h0 : ∀ w,P w→bit w=false→False)
    (h1 : ∀ w,P w→bit w=true→False) : ∀ w,¬P w := by
  intro w hw
  cases hb : bit w
  · exact h0 w hw hb
  · exact h1 w hw hb

#print axioms restricted_interface
#print axioms zero_parent_pair
#print axioms zero_exclusion
#print axioms prefix_negative
#print axioms failed_row
#print axioms bit_eliminate
end PrefixTable
