import Std

namespace ROOT2927

/-- A monotone maximum failure-depth profile on r+1 tolerance levels, with
all depths < r, has adjacent equal depths. Constants are exterior. -/
theorem adjacent_plateau (r : Nat)
    (m : Nat → Nat)
    (bound : ∀ j ≤ r, m j < r)
    (mono : ∀ j < r, m j ≤ m (j+1)) :
    ∃ j < r, m j = m (j+1) := by
  classical
  apply Classical.byContradiction
  intro h
  have step : ∀ j ≤ r, j ≤ m j := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j < r := by omega
      have hle := mono j hj'
      have hne : m j ≠ m (j+1) := fun heq => h ⟨j,hj',heq⟩
      have hprev := ih (by omega)
      omega
  have h1 := step r (Nat.le_refl r)
  have h2 := bound r (Nat.le_refl r)
  omega

/-- Soundness kernel: a successful proposed extension with true positive
witness cannot exist at the larger tolerance once its common maximum
prefix depth has been reached. -/
theorem no_extension_at_plateau
    {T F W : Type} (tight loose : T → Prop)
    (depth : T → Nat) (Val : F → W → Prop)
    (fails : T → F → Prop) (append : T → F → W → T)
    (d : Nat)
    (loose_max : ∀ t, loose t → depth t ≤ d)
    (next_depth : ∀ t F w, depth (append t F w) = depth t + 1)
    (next_valid : ∀ t F w, tight t → fails t F → Val F w →
      loose (append t F w))
    {t : T} {F : F} (ht : tight t) (hd : depth t = d)
    (hf : fails t F) : ¬ ∃ w, Val F w := by
  rintro ⟨w,hw⟩
  have hb := loose_max _ (next_valid t F w ht hf hw)
  rw [next_depth,hd] at hb
  omega

/-- At the correct advice the verifier has no loose-valid false claim
on a positive input, regardless of how the preceding transcript was chosen.
The actual sampling concentration is established externally. -/
theorem soundness_transcript
    {T F W : Type} (loose : T → Prop)
    (depth : T → Nat) (Val : F → W → Prop)
    (fails : T → F → Prop) (append : T → F → W → T)
    (d : Nat)
    (loose_max : ∀ t, loose t → depth t ≤ d)
    (next_depth : ∀ t F w, depth (append t F w) = depth t + 1)
    (next_valid : ∀ t F w, loose t → fails t F → Val F w →
      loose (append t F w))
    {t : T} {F : F} (hd : depth t = d) (hf : fails t F)
    (hp : ∃ w, Val F w) : ¬ loose t := by
  intro ht
  exact no_extension_at_plateau loose loose depth Val fails append d
    loose_max next_depth next_valid ht hd hf hp

/-- On a simultaneous good random bank, finitely many advice predicates
certify UNSAT for one common advice. Existentially test each advice only
after an NP query has excluded a positive counterexample to its soundness.
This is the deterministic core of the randomized Boolean-hierarchy collapse. -/
theorem bank_bridge {I F W C Y : Type} (Val : F → W → Prop)
    (accept : I → F → C → Prop) (query : Y → F)
    (correct : ∃ i,
      (∀ f w c, Val f w → ¬ accept i f c) ∧
      (∀ f, (¬ ∃ w, Val f w) → ∃ c, accept i f c)) :
    (∃ y, ¬ ∃ w, Val (query y) w) ↔
    (∃ i, (¬ ∃ f w c, Val f w ∧ accept i f c) ∧
      ∃ y c, accept i (query y) c) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨i,hs,hc⟩ := correct
    obtain ⟨c,ha⟩ := hc (query y) hy
    refine ⟨i,?_,y,c,ha⟩
    rintro ⟨f,w,c',hv,hac⟩
    exact hs f w c' hv hac
  · rintro ⟨i,hs,y,c,ha⟩
    refine ⟨y,?_⟩
    rintro ⟨w,hw⟩
    exact hs ⟨query y,w,c,hw,ha⟩

#print axioms bank_bridge
#print axioms adjacent_plateau
#print axioms no_extension_at_plateau
#print axioms soundness_transcript
end ROOT2927
