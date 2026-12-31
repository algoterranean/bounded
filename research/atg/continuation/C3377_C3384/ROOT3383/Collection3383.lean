import Std
namespace Root3383

def run {C : Type} (step : C → C) (c : C) : Nat → C
  | 0 => c
  | n+1 => step (run step c n)

theorem run_add {C : Type} (step : C → C) (c : C) (m n : Nat) :
    run step c (m+n) = run step (run step c m) n := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [Nat.add_succ]; simp [run,ih]

theorem run_absorb {C : Type} (step : C → C) (c : C)
    (h : step c = c) (n : Nat) : run step c n = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih,h]

theorem supplied_replay {C : Type} (step : C → C) (initial terminal : C)
    {n B : Nat} (ht : run step initial n = terminal)
    (ha : step terminal = terminal) (hB : n ≤ B) :
    run step initial B = terminal := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hB
  rw [hk, run_add, ht, run_absorb step terminal ha]

theorem two_receipts_same_terminal {C : Type} (step : C → C) (initial c₁ c₂ : C)
    {n₁ n₂ : Nat} (h₁ : run step initial n₁ = c₁) (h₂ : run step initial n₂ = c₂)
    (a₁ : step c₁ = c₁) (a₂ : step c₂ = c₂) : c₁ = c₂ := by
  have h₁' := supplied_replay step initial c₁ h₁ a₁ (Nat.le_max_left n₁ n₂)
  have h₂' := supplied_replay step initial c₂ h₂ a₂ (Nat.le_max_right n₁ n₂)
  exact h₁'.symm.trans h₂'

-- Abstract bare proof interface after one collection instance.
-- Witness extraction is existential from actual Q, not a generic FP SAT finder.
theorem common_bound_sign_iff {F W Z : Type} (f : F) (dummy : W)
    (Val : F → W → Prop) (Q : F → W → Z → Prop)
    (sign : Z → Bool) (sim : F → Bool) (len : Z → Nat) (B : Nat)
    (allQ : ∀ w, ∃ z, Q f w z ∧ len z ≤ B)
    (replay : ∀ w z, Q f w z → len z ≤ B → sign z = sim f)
    (yes : ∀ w z, Q f w z → sign z = true → ∃ a, Val f a)
    (no : ∀ w z, Q f w z → sign z = false → ¬ Val f w) :
    sim f = true ↔ ∃ a, Val f a := by
  constructor
  · intro hs
    obtain ⟨z,hq,hb⟩ := allQ dummy
    exact yes dummy z hq ((replay dummy z hq hb).trans hs)
  · rintro ⟨w,hw⟩
    obtain ⟨z,hq,hb⟩ := allQ w
    cases hs : sim f with
    | true => rfl
    | false => exact False.elim ((no w z hq ((replay w z hq hb).trans hs)) hw)

theorem finite_bound_widen {F W Z : Type} (Q : F → W → Z → Prop)
    (len : Z → Nat) {B B' : Nat}
    (h : ∀ f w, ∃ z, Q f w z ∧ len z ≤ B) (hle : B ≤ B') :
    ∀ f w, ∃ z, Q f w z ∧ len z ≤ B' := by
  intro f w
  obtain ⟨z,hq,hz⟩ := h f w
  exact ⟨z,hq,Nat.le_trans hz hle⟩

#print axioms run_add
#print axioms run_absorb
#print axioms supplied_replay
#print axioms two_receipts_same_terminal
#print axioms common_bound_sign_iff
#print axioms finite_bound_widen
end Root3383
