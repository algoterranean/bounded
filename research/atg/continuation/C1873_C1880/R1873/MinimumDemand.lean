import Std
namespace R1873

-- Abstract actual checked prefix-negative record, with checked projection.
theorem certifiedMin {W C : Type} (sat : W → Prop) (less : W → W → Prop)
    (neg : W → C → Prop)
    (safe : ∀ w c, neg w c → ∀ z, less z w → ¬sat z)
    (w : W) (hw : sat w) (c : C) (hc : neg w c) :
    sat w ∧ ∀ z, sat z → ¬less z w := by
  exact ⟨hw,fun z hz hlt => safe w c hc z hlt hz⟩

-- A prioritized witness order reflects the minimized projected coordinate.
theorem projectedMin {Y W : Type} (P : Y → Prop) (V : W → Prop)
    (project : W → Y) (lessY : Y → Y → Prop) (lessW : W → W → Prop)
    (projects : ∀ w, V w → P (project w))
    (lift : ∀ y, P y → ∃ w, V w ∧ project w = y)
    (prior : ∀ z w, lessY (project z) (project w) → lessW z w)
    (w : W) (hw : V w) (hm : ∀ z, V z → ¬lessW z w) :
    P (project w) ∧ ∀ y, P y → ¬lessY y (project w) := by
  refine ⟨projects w hw,?_⟩
  intro y hy hl
  obtain ⟨z,hz,hp⟩ := lift y hy
  exact hm z hz (prior z w (by simpa [hp] using hl))

-- A sign decision on every actual represented list position cannot switch
-- from true to false if checked local continuation holds.
theorem noFall (b : Nat → Bool) (n : Nat) (h0 : b 0 = true)
    (step : ∀ i, i < n → b i = true → b (i+1) = true) : b n = true := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact step n (Nat.lt_succ_self n) (ih (fun i hi => step i (Nat.lt_trans hi (Nat.lt_succ_self n))))

-- A rejected zero child excludes any smaller witness that differs at this bit.
theorem greedyMin {W : Type} (sat : W → Prop) (less : W → W → Prop)
    (rejectZero : Nat → W → Prop) (w : W) (hw : sat w)
    (firstDifference : ∀ z, less z w → ∃ i, rejectZero i z)
    (zeroSafe : ∀ i z, rejectZero i z → ¬sat z) :
    sat w ∧ ∀ z, sat z → ¬less z w := by
  refine ⟨hw,?_⟩
  intro z hz hl
  obtain ⟨i,hi⟩ := firstDifference z hl
  exact zeroSafe i z hi hz

-- A finite named demand witness persists under checked inclusions.
theorem persistDemand {A B : Type} (F : A → Prop) (G : B → Prop)
    (embed : A → B) (preserve : ∀ x, F x → G (embed x))
    (h : ∃ x, F x) : ∃ y, G y := by
  obtain ⟨x,hx⟩ := h
  exact ⟨embed x,preserve x hx⟩

#print axioms certifiedMin
#print axioms projectedMin
#print axioms noFall
#print axioms greedyMin
#print axioms persistDemand
end R1873
