import Std
namespace ROOT2135

inductive Path {X : Type} (step : X → X → Prop) : X → X → Prop where
  | refl (x) : Path step x x
  | cons {x a z} : step x a → Path step a z → Path step x z

theorem lift_chain {X Y : Type} (R : X → Y → Prop)
    (step : X → X → Prop) (real : Y → Y → Prop)
    (liftStep : ∀ x x' y, R x y → step x x' →
      ∃ y', real y y' ∧ R x' y') :
    ∀ x z, Path step x z → ∀ y, R x y →
      ∃ y', Path real y y' ∧ R z y' := by
  intro x z h
  induction h with
  | refl x =>
    intro y hr
    exact ⟨y, Path.refl y, hr⟩
  | cons hs _ ih =>
    intro y hr
    obtain ⟨y', hy, hr'⟩ := liftStep _ _ _ hr hs
    obtain ⟨y'', hp, hf⟩ := ih y' hr'
    exact ⟨y'', Path.cons hy hp, hf⟩

theorem contract_unique {X Y C : Type} (f : X → Y)
    (V : X → Y → C → Prop)
    (sound : ∀ x y c, V x y c → y = f x) :
    ∀ x y z c c', V x y c → V x z c' → y = z := by
  intro x y z c c' hy hz
  exact (sound x y c hy).trans (sound x z c' hz).symm

theorem real_soundness {S V : Type} (pass : S → V → Prop)
    (h : S → V) (bad : S → Prop) (actualPass : S → Prop)
    (sound : ∀ s, ¬ bad s → pass s (h s) → actualPass s)
    (wins : ∀ s, ¬ actualPass s) :
    ∀ s, pass s (h s) → ¬ ¬ bad s := by
  intro s hp hn
  exact wins s (sound s hn hp)

theorem coverage_bound (eligible uniformMass actualMass err hybrid scale : Nat)
    (coverage : eligible ≤ scale * uniformMass)
    (transfer : uniformMass ≤ actualMass + hybrid)
    (sound : actualMass ≤ err) :
    eligible ≤ scale * (err + hybrid) := by
  exact Nat.le_trans coverage (Nat.mul_le_mul_left scale (Nat.le_trans transfer (Nat.add_le_add_right sound hybrid)))

#print axioms lift_chain
#print axioms contract_unique
#print axioms real_soundness
#print axioms coverage_bound
end ROOT2135
