import Std

namespace A1274

theorem missing_lt (n : Nat) (l : List Nat) (h : l.length < n) :
    ∃ x, x < n ∧ x ∉ l := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ∈ l
    · have he : (l.erase n).length = l.length - 1 :=
        List.length_erase_of_mem hn
      have hp : 0 < l.length := by
        cases l with
        | nil => simp at hn
        | cons _ _ => simp
      have hl : (l.erase n).length < n := by omega
      obtain ⟨x, hx, hxm⟩ := ih (l.erase n) hl
      refine ⟨x, by omega, ?_⟩
      intro hxl
      have hne : x ≠ n := by omega
      exact hxm ((List.mem_erase_of_ne hne).mpr hxl)
    · exact ⟨n, by omega, hn⟩

theorem diagonal_choice (q : Nat) (outputs : List Nat)
    (h : outputs.length ≤ q^3) :
    ∃ x, x < q^3 + 1 ∧ x ∉ outputs :=
  missing_lt _ _ (by omega)

#print axioms missing_lt
#print axioms diagonal_choice

end A1274
