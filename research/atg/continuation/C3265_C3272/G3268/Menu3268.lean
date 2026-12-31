import Std
namespace G3268
theorem blocked_menu {B W : Type} (inRange : B → Prop)
    (menu : List B) (pass : W → Prop)
    (lift : (∀ b ∈ menu, inRange b) → ∃ w, pass w)
    (blocked : ∀ w, ¬pass w) :
    ¬ (∀ b ∈ menu, inRange b) := by
  intro h
  obtain ⟨w, hw⟩ := lift h
  exact blocked w hw

theorem dedup_guard {B : Type} (Q : B → Prop) (L K : List B)
    (same : ∀ b, b ∈ K ↔ b ∈ L) :
    (∀ b ∈ K, Q b) ↔ (∀ b ∈ L, Q b) := by
  constructor
  · intro h b hb
    exact h b ((same b).mpr hb)
  · intro h b hb
    exact h b ((same b).mp hb)

theorem positive_guess {B : Type} (R : B → Prop)
    {missing guessed : List B}
    (h : ∀ b ∈ guessed, R b)
    (partition : ∀ b ∈ missing, ¬R b) :
    ∀ b ∈ missing, b ∉ guessed := by
  intro b hb hg
  exact partition b hb (h b hg)

-- Minimal missing-count argument on finite DISTINCT descriptor sets.
theorem unguessed_missing {B : Type} [DecidableEq B]
    (R : B → Prop) [DecidablePred R] (L P U : List B)
    (split : L = P ++ U)
    (pos : ∀ b ∈ P, R b)
    (minimum : U.length ≤ (L.filter fun b => !decide (R b)).length) :
    ∀ b ∈ U, ¬R b := by
  have hp : P.filter (fun b => !decide (R b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [pos a ha]
  have hc : U.length ≤ (U.filter fun b => !decide (R b)).length := by
    simpa [split,List.filter_append,hp] using minimum
  have he : (U.filter fun b => !decide (R b)) = U :=
    List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp (Nat.le_antisymm (List.length_filter_le _ _) hc))
  intro b hb
  have hm : b ∈ U.filter (fun b => !decide (R b)) := by rw [he]; exact hb
  simpa using (List.mem_filter.mp hm).2

theorem gap_projection {B : Type} (R : B → Prop)
    {a : B} (U : List B) (h : ∀ b ∈ U, ¬ R b)
    (ha : a ∈ U) : ¬ R a := h a ha

#print axioms blocked_menu
#print axioms dedup_guard
#print axioms positive_guess
#print axioms unguessed_missing
#print axioms gap_projection
end G3268
