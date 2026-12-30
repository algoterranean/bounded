import Std
namespace ATG.PaperII.PrefixReplay1539

/-- A single represented prototype supplies both directions of every
completion transport. No collective choice of future witnesses is needed. -/
theorem prototype_mask {I W V : Type} (P : W → Prop) (Q : I → V → Prop)
    (forward : ∀ i w, P w → ∃ v, Q i v) :
    (∃ w, P w) → ∀ i, ∃ v, Q i v := by
  intro h i
  obtain ⟨w,hw⟩ := h
  exact forward i w hw

theorem prototype_no {I W V : Type} (P : W → Prop) (Q : I → V → Prop)
    (backward : ∀ i v, Q i v → ∃ w, P w)
    (omitted : ¬ ∃ w, P w) : ∀ i v, ¬ Q i v :=
  fun i v hv => omitted (backward i v hv)

/-- Every live prefix is extendible by a bit and a semantic state.
Iterate externally finite standard stages; no infinite/compactness claim. -/
theorem finite_prefix {S : Nat → Type} (Good : ∀ n,S n → Prop)
    (step : ∀ n (x : S n), Good n x → ∃ y : S (n+1), Good (n+1) y)
    (base : ∃ x : S 0, Good 0 x) :
    ∀ n, ∃ x : S n, Good n x := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    exact step n x hx

/-- If degree is opposite to own class bit neither completion works. -/
theorem diagonal (b : Bool) : b != !b = true := by cases b <;> decide
#print axioms prototype_mask
#print axioms prototype_no
#print axioms finite_prefix
end ATG.PaperII.PrefixReplay1539
