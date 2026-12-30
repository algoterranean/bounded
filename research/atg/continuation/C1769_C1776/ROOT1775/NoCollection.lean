import Std
namespace ATGRoot1775

theorem extras_above_child (parent child extra : Nat) (lt : child < parent)
    (h : parent ≤ extra) : child < extra :=
  Nat.lt_of_lt_of_le lt h

theorem invariants_append (parent child : Nat) (extras : List Nat)
    (lt : child < parent) (h : ∀ e ∈ extras, parent ≤ e) :
    ∀ e ∈ child :: extras, child ≤ e := by
  intro e he
  simp at he
  rcases he with rfl | hmem
  · exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_of_lt lt) (h _ hmem)

theorem no_bounded_response (formulaNeg : Prop) (certBelow : Prop)
    (hneg : formulaNeg) (hno : ¬certBelow)
    (collection : formulaNeg → certBelow) : False :=
  hno (collection hneg)

theorem fixed_window_failure {F W : Type}
    (inWindow : F → Prop) (sat : F → Prop) (under : F → W → Prop)
    (readout : W → F)
    (window : ∀ w, inWindow (readout w))
    (neg : ∀ w, ¬sat (readout w))
    (exclude : ∀ w, ¬under (readout w) w) :
    ¬ ∃ w, ∀ f, inWindow f → (sat f ∨ under f w) := by
  rintro ⟨w,h⟩
  rcases h (readout w) (window w) with hs | hc
  · exact neg w hs
  · exact exclude w hc

theorem pointwise_does_not_fix_window {F W : Type}
    (inWindow : F → Prop) (sat : F → Prop) (under : F → W → Prop)
    (readout : W → F)
    (window : ∀ w, inWindow (readout w))
    (neg : ∀ w, ¬sat (readout w))
    (exclude : ∀ w, ¬under (readout w) w)
    (pointwise : ∀ f, sat f ∨ ∃ w, under f w) (w : W) :
    ∃ f, inWindow f ∧ ¬sat f ∧ ¬under f w ∧ ∃ w', under f w' := by
  refine ⟨readout w,window w,neg w,exclude w,?_⟩
  rcases pointwise (readout w) with hs | hb
  · exact False.elim (neg w hs)
  · exact hb

#print axioms extras_above_child
#print axioms invariants_append
#print axioms no_bounded_response
#print axioms fixed_window_failure
#print axioms pointwise_does_not_fix_window
end ATGRoot1775
