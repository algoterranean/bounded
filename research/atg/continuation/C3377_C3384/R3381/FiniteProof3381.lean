import Std
namespace FiniteProof3381
structure Stage (C X Z : Type) where
  code : List X → C
  receipt : List X → X → Z

def Win {C X Z : Type} (Q : C → X → Z → Prop) (allowed : X → Prop) :
    List (Stage C X Z) → List X → Prop
  | [], _ => False
  | s :: ss, h => ∀ x, allowed x →
      Q (s.code h) x (s.receipt h x) ∨ Win Q allowed ss (h ++ [x])

theorem finite_prefix {C X Z : Type} {Q : C → X → Z → Prop}
    {allowed : X → Prop} {bc : C → Prop} {bz : Z → Prop}
    (ss : List (Stage C X Z)) (h : List X)
    (hh : ∀ x ∈ h, allowed x)
    (bound : ∀ s ∈ ss, ∀ hs, (∀ x ∈ hs, allowed x) →
      bc (s.code hs) ∧ ∀ x, allowed x → bz (s.receipt hs x))
    (win : Win Q allowed ss h) :
    ∃ c, bc c ∧ ∀ x, allowed x → ∃ z, bz z ∧ Q c x z := by
  classical
  induction ss generalizing h with
  | nil => exact False.elim win
  | cons s ss ih =>
    have hb := bound s (by simp) h hh
    by_cases good : ∀ x, allowed x → ∃ z, bz z ∧ Q (s.code h) x z
    · exact ⟨s.code h, hb.1, good⟩
    · have bad : ∃ x, allowed x ∧ ∀ z, bz z → ¬ Q (s.code h) x z := by
        apply Classical.byContradiction
        intro hn
        apply good
        intro x hx
        apply Classical.byContradiction
        intro hnz
        exact hn ⟨x, hx, fun z hzb hq => hnz ⟨z,hzb,hq⟩⟩
      obtain ⟨x, hx, hz⟩ := bad
      have hw := win x hx
      rcases hw with hw | hw
      · exact False.elim (hz (s.receipt h x) (hb.2 x hx) hw)
      · apply ih (h ++ [x]) _ _ hw
        · intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact hh y hy
          · simpa [hy] using hx
        · intro a ha
          exact bound a (by simp [ha])

theorem same_state {S : Type} {step : S → S} {r s : Nat → S}
    {a b : Nat} (init : r 0 = s 0)
    (hr : ∀ j < a, r (j+1) = step (r j))
    (hs : ∀ j < b, s (j+1) = step (s j)) :
    ∀ j, j ≤ a → j ≤ b → r j = s j := by
  intro j
  induction j with
  | zero => exact fun _ _ => init
  | succ j ih =>
    intro ha hb
    rw [hr j (by omega), hs j (by omega), ih (by omega) (by omega)]

theorem first_terminal_unique {S : Type} {step : S → S} {halt : S → Prop}
    {r s : Nat → S} {a b : Nat} (init : r 0 = s 0)
    (hr : ∀ j < a, r (j+1) = step (r j))
    (hs : ∀ j < b, s (j+1) = step (s j))
    (lr : ∀ j < a, ¬halt (r j)) (ls : ∀ j < b, ¬halt (s j))
    (er : halt (r a)) (es : halt (s b)) : a = b ∧ r a = s b := by
  have he := same_state init hr hs
  have hab : a = b := by
    apply Classical.byContradiction
    intro h
    rcases Nat.lt_or_gt_of_ne h with h | h
    · apply ls a h
      rw [←he a (by omega) (by omega)]
      exact er
    · apply lr b h
      rw [he b (by omega) (by omega)]
      exact es
  subst b
  exact ⟨rfl, he a (by omega) (by omega)⟩
#print axioms finite_prefix
#print axioms same_state
#print axioms first_terminal_unique
end FiniteProof3381
