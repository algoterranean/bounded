import Std
namespace R1929

theorem packStable {I W : Type} (val : I → W → Prop) (marked : I → Prop)
    (row : I → W) (good : ∀ i, marked i → val i (row i))
    (futureAbsent : ∀ i w, ¬marked i → ¬val i w) :
    ∀ i, marked i ↔ ∃ w, val i w := by
  intro i
  constructor
  · intro h; exact ⟨row i,good i h⟩
  · intro h
    obtain ⟨w,hw⟩ := h
    classical
    apply Classical.byContradiction
    intro hm
    exact futureAbsent i w hm hw

theorem retainedSafe {F W : Type} (val : F → W → Prop) (retained hidden accepted : F → Prop)
    (confine : ∀ f, accepted f → retained f ∨ hidden f)
    (strip : ∀ f, ¬hidden f)
    (safe : ∀ f w, retained f → ¬val f w) : ∀ f w, accepted f → ¬val f w := by
  intro f w h
  rcases confine f h with hr | hh
  · exact safe f w hr
  · exact False.elim (strip f hh)

theorem boundedContinuation {P S R : Type} (pack : P) (visible : P → S) (later : S → R)
    (nonce : R) (excluded : ∀ p, later (visible p) ≠ nonce) :
    later (visible pack) ≠ nonce := excluded pack

theorem halfTransition (v : Nat → Bool) (n : Nat) (h0 : v 0 = true) (hn : v n = false)
    (step : ∀ i, i < n → v i = true → v (i+1) = true) : False := by
  have h : ∀ j, j ≤ n → v j = true := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih => intro hj; exact step j (by omega) (ih (by omega))
  rw [h n (Nat.le_refl n)] at hn
  contradiction

theorem ambientStatusAgreement {W C : Type} (Bval Aval : W → Prop) (Bneg : C → Prop)
    (posPersist : ∀ w, Bval w → Aval w)
    (negSafeAmbient : ∀ c, Bneg c → ∀ w, ¬Aval w)
    (Bcomplete : (∃ w, Bval w) ∨ ∃ c, Bneg c) :
    (∃ w, Bval w) ↔ ∃ w, Aval w := by
  constructor
  · intro h; obtain ⟨w,hw⟩ := h; exact ⟨w,posPersist w hw⟩
  · intro h
    rcases Bcomplete with hb | ⟨c,hc⟩
    · exact hb
    · obtain ⟨w,hw⟩ := h; exact False.elim (negSafeAmbient c hc w hw)

#print axioms packStable
#print axioms retainedSafe
#print axioms boundedContinuation
#print axioms halfTransition
#print axioms ambientStatusAgreement
end R1929
