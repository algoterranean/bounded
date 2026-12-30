import Std
namespace ATG.NCO1721
/-- Absolute fixed-clock source acceptance in a full cut gives
both-polarity coNP correctness exactly when errors are absent. -/
theorem no_error_iff {F : Type} (Sat Accept : F → Prop)
    (absolute : ∀ f,(Accept f ↔ ¬Sat f)) :
    ∀ f, ¬((Sat f ∧ Accept f) ∨ (¬Sat f ∧ ¬Accept f)) := by
  intro f h
  rcases h with h|h
  · exact (absolute f).mp h.2 h.1
  · exact h.2 ((absolute f).mpr h.1)
theorem error_blocks {F : Type} (Sat Accept : F → Prop) (f : F)
    (error : (Sat f ∧ Accept f) ∨ (¬Sat f ∧ ¬Accept f)) :
    ¬∀ x,Accept x ↔ ¬Sat x := by
  intro h
  exact no_error_iff Sat Accept h f error
/-- Clock wrapper preserves accepting branch existence, not
arbitrary source outputs or runtime. -/
theorem wrapper_transfer {F : Type} (Sat Src Wrap : F → Prop)
    (equiv : ∀ f, Wrap f ↔ Src f)
    (correct : ∀ f,Src f ↔ ¬Sat f) :
    ∀ f,Wrap f ↔ ¬Sat f := by
  intro f
  exact (equiv f).trans (correct f)
#print axioms no_error_iff
#print axioms error_blocks
#print axioms wrapper_transfer
end ATG.NCO1721
