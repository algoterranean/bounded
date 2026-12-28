import Std
set_option autoImplicit false
namespace Z1294

-- A uniformly proved existential implication is robust in every actual
-- predecessor witness, not just one preferred witness.
theorem implication_robust {Index Witness : Type}
    (Edge : Index → Index → Prop) (R : Index → Witness → Prop)
    (cert : ∀ n m, Edge n m → (∃ w, R n w) → ∃ v, R m v)
    (n m : Index) (w : Witness) (he : Edge n m) (hw : R n w) :
    ∃ v, R m v :=
  cert n m he ⟨w,hw⟩

-- Herbrand candidate disjunction is selected by direct target validation.
theorem finite_candidate_sound {Index Witness : Type}
    (Edge : Index → Index → Prop) (R : Index → Witness → Prop)
    (n m : Index) (w : Witness) (cands : List Witness)
    (he : Edge n m) (hw : R n w)
    (cert : ¬Edge n m ∨ ¬R n w ∨ ∃ v ∈ cands, R m v) :
    ∃ v ∈ cands, R m v := by
  rcases cert with h | h | h
  · exact False.elim (h he)
  · exact False.elim (h hw)
  · exact h

-- Bounded answer branching need not identify the genuine answer vector.
theorem branch_lift_sound {Answer Witness : Type}
    (R : Witness → Prop) (out : Answer → Witness)
    (alts : List Answer) (genuine : Answer)
    (covers : genuine ∈ alts) (good : R (out genuine)) :
    ∃ a ∈ alts, R (out a) :=
  ⟨genuine,covers,good⟩

-- Weakening by arbitrary prefix failure disjuncts preserves winning.
theorem prefix_weakening (p q r winning : Prop) (hw : winning) :
    p ∨ q ∨ r ∨ winning :=
  Or.inr (Or.inr (Or.inr hw))

-- Same actual key, genuine NO, delayed verifying witness gives a failure.
theorem delayed_actual_failure {Key Witness : Type}
    (Val : Key → Witness → Prop) (NO : Key → Prop)
    (f g : Key) (w : Witness) (eqKey : f=g)
    (neg : NO f) (hw : Val g w) :
    NO g ∧ Val g w := by
  subst g
  exact ⟨neg,hw⟩

#print axioms implication_robust
#print axioms finite_candidate_sound
#print axioms branch_lift_sound
#print axioms prefix_weakening
#print axioms delayed_actual_failure
end Z1294
