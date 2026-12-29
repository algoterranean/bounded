import Std
namespace G1900

inductive Response (W C : Type) where
  | neg (c : C)
  | min (w : W) (c : C)

/-- A checked NEG on a known-positive fallback is immediately unsafe.
A checked MIN with non-fallback positive word projects a signature on
an independently known-positive literal, also unsafe. -/
theorem forced_min {W C : Type} (fallback : W)
    (Val : W → Prop) (NegF NegLess : C → Prop)
    (ForbiddenSig : Prop)
    (fallbackVal : Val fallback)
    (transport : ∀ w, Val w → w ≠ fallback → ForbiddenSig)
    (safeF : ∀ c, NegF c → ¬ Val fallback)
    (safeB : ¬ ForbiddenSig)
    (r : Response W C)
    (checked : match r with
      | .neg c => NegF c
      | .min w c => Val w ∧ NegLess c) :
    ∃ c, r = .min fallback c ∧ NegLess c := by
  cases r with
  | neg c => exact False.elim ((safeF c checked) fallbackVal)
  | min w c =>
    have he : w = fallback := by
      apply Classical.byContradiction
      intro hn
      exact safeB (transport w checked.1 hn)
    subst w
    exact ⟨c,rfl,checked.2⟩

/-- Full minimum, not merely sound negative, requires the extra
signature-existence query remain genuinely negative. -/
theorem less_forbidden {W : Type} (ValLess : W → Prop)
    (ForbiddenSig : Prop) (transport : ∀ w, ValLess w → ForbiddenSig)
    (safeB : ¬ ForbiddenSig) : ∀ w, ¬ ValLess w :=
  fun w hw => safeB (transport w hw)

/-- Exact log freshness: an accepted signature on a keptOut message
is unissued if every issued literal is distinct from that message. -/
theorem forbidden_unissued {F : Type} (target : F) (log : List F)
    (keptOut : ∀ x ∈ log, x ≠ target) : target ∉ log := by
  intro h
  exact keptOut target h rfl

/-- Even true positive-only fallback demand can force a nonambient
minimum when a smaller forbidden witness exists ambiently. -/
theorem not_ambient_min {W : Type} (fallback : W)
    (val : W → Prop) (lt : W → W → Prop)
    (ambientLess : ∃ w, val w ∧ lt w fallback) :
    ¬ (∀ w, val w → ¬ lt w fallback) := by
  intro h
  obtain ⟨w,hv,hl⟩ := ambientLess
  exact h w hv hl

#print axioms forced_min
#print axioms less_forbidden
#print axioms forbidden_unissued
#print axioms not_ambient_min
end G1900
