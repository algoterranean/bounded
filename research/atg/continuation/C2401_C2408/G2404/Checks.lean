import Lean
namespace G2404
theorem verdict_agrees (AmbientYes : Prop) (representedYes : Bool)
    (yesSound : representedYes = true → AmbientYes)
    (noSound : representedYes = false → ¬ AmbientYes) :
    AmbientYes ↔ representedYes = true := by
  constructor
  · intro h; cases hB : representedYes with
    | false => exact False.elim (noSound hB h)
    | true => rfl
  · exact yesSound

theorem three_boundary (T : Nat) (Y : Nat → Prop) [DecidablePred Y] :
    ¬Y 0 ∨ Y T ∨ ∃ v, v < T ∧ Y v ∧ ¬Y (v+1) := by
  induction T with
  | zero => by_cases h : Y 0
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
  | succ T ih =>
    rcases ih with h | h | ⟨v,hv,hY,hn⟩
    · exact Or.inl h
    · by_cases h' : Y (T+1)
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨T,Nat.lt_succ_self T,h,h'⟩)
    · exact Or.inr (Or.inr ⟨v,Nat.lt_trans hv (Nat.lt_succ_self T),hY,hn⟩)

theorem no_total_prefix (T : Nat) (Y P : Nat → Prop) [DecidablePred Y]
    (h0 : P 0) (hT : ¬P T) (hstep : ∀ v, v < T → P v → P (v+1))
    (hcorrect : ∀ v, v ≤ T → (Y v ↔ P v)) : False := by
  rcases three_boundary T Y with hz | ht | ⟨v,hv,hy,hn⟩
  · exact hz ((hcorrect 0 (Nat.zero_le T)).mpr h0)
  · exact hT ((hcorrect T (Nat.le_refl T)).mp ht)
  · exact hn ((hcorrect (v+1) (Nat.succ_le_of_lt hv)).mpr
      (hstep v hv ((hcorrect v (Nat.le_of_lt hv)).mp hy)))

theorem all_choice_sound {X C : Type} (L : X → Prop) (valid : X → C → Prop)
    (yes : X → C → Prop) (correct : ∀ x c, valid x c → (yes x c ↔ L x))
    (cover : ∀ x, ∃ c, valid x c) (x : X) :
    L x ↔ ∃ c, valid x c ∧ yes x c := by
  constructor
  · intro h; obtain ⟨c,hc⟩ := cover x; exact ⟨c,hc,(correct x c hc).mpr h⟩
  · intro ⟨c,hv,hy⟩; exact (correct x c hv).mp hy

theorem one_step_reach {V : Type} (R : Nat → V → Prop) (E : V → V → Prop)
    (recurrence : ∀ d v, R (d+1) v ↔ R d v ∨ ∃ w, R d w ∧ E w v)
    (d : Nat) (u v : V) (hu : R d u) (he : E u v) : R (d+1) v :=
  (recurrence d v).mpr (Or.inr ⟨u,hu,he⟩)

#print axioms verdict_agrees
#print axioms three_boundary
#print axioms no_total_prefix
#print axioms all_choice_sound
#print axioms one_step_reach
end G2404
