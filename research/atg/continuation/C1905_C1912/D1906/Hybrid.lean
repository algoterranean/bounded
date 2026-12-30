import Std
namespace D1906

def firstValid (val : α → Prop) [DecidablePred val] : List α → Option α
  | [] => none
  | a::as => if val a then some a else firstValid val as

theorem candidate_coverage (val : α → Prop) [DecidablePred val] (xs : List α)
    (actual : α) (hin : actual ∈ xs) (hv : val actual) :
    ∃ w, firstValid val xs = some w ∧ val w := by
  induction xs with
  | nil => simp at hin
  | cons a as ih =>
    by_cases ha : val a
    · exact ⟨a, by simp [firstValid, ha], ha⟩
    · have hh : actual ∈ as := by
        rcases List.mem_cons.mp hin with h | h
        · exact False.elim (ha (h ▸ hv))
        · exact h
      obtain ⟨w, he, hw⟩ := ih hh
      exact ⟨w, by simp [firstValid,ha,he], hw⟩

theorem same_projected_menu_same_answer (val : α → Prop) [DecidablePred val]
    (a b : List α) (h : a = b) : firstValid val a = firstValid val b := by rw [h]

theorem current_challenge_cannot_win (val : α → Prop) [DecidablePred val]
    (menu : List α) (actual : α) (hin : actual ∈ menu)
    (no : firstValid val menu = none) : ¬ val actual := by
  intro h
  obtain ⟨w, he, _⟩ := candidate_coverage val menu actual hin h
  rw [no] at he
  cases he

theorem lex_patch (lead block a b : Nat) (ha : a < block) :
    lead + a < lead + block + b := by omega

#print axioms candidate_coverage
#print axioms same_projected_menu_same_answer
#print axioms current_challenge_cannot_win
#print axioms lex_patch
end D1906
