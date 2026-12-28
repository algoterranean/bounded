import Std

namespace A1282

theorem bound_nodup (q : Nat) (l : List Nat) (hn : l.Nodup)
    (hb : ∀ x ∈ l, x < q) : l.length ≤ q := by
  induction q generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs =>
      have hx := hb x (by simp)
      omega
  | succ q ih =>
    by_cases hq : q ∈ l
    · have hne : ¬ q ∈ l.erase q := hn.not_mem_erase
      have hz : ∀ x ∈ l.erase q, x < q := by
        intro x hx
        have h1 := hb x (List.mem_of_mem_erase hx)
        have h2 : x ≠ q := by
          intro h
          subst x
          exact hne hx
        omega
      have hl := ih (l.erase q) (hn.erase q) hz
      have he := List.length_erase_of_mem hq
      omega
    · have hz : ∀ x ∈ l, x < q := by
        intro x hx
        have h1 := hb x hx
        have h2 : x ≠ q := by
          intro h
          subst x
          exact hq hx
        omega
      have hl := ih l hn hz
      omega

theorem collision (q : Nat) (s : Nat → Nat)
    (hb : ∀ i < q+1, s i < q) :
    ∃ i j, i < q+1 ∧ j < q+1 ∧ i ≠ j ∧ s i = s j := by
  by_cases h : ∃ i j, i < q+1 ∧ j < q+1 ∧ i ≠ j ∧ s i = s j
  · exact h
  · exfalso
    let l := (List.range (q+1)).map s
    have hd : l.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      dsimp [l]
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
      intro i j hi hj hij he
      exact h ⟨i,j,List.mem_range.mp hi,List.mem_range.mp hj,hij,he⟩
    have hbb : ∀ x ∈ l, x < q := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hb i (List.mem_range.mp hi)
    have hl := bound_nodup q l hd hbb
    simp [l] at hl
    omega

theorem fooling_set_error (q : Nat) (s : Nat → Nat)
    (hb : ∀ i < q+1, s i < q)
    (verdict : Nat → Nat → Bool) :
    (∃ i < q+1, verdict (s i) i = false) ∨
    (∃ i j, i < q+1 ∧ j < q+1 ∧ i ≠ j ∧ verdict (s i) j = true) := by
  by_cases h : ∃ i < q+1, verdict (s i) i = false
  · exact Or.inl h
  · obtain ⟨i,j,hi,hj,hne,hs⟩ := collision q s hb
    refine Or.inr ⟨i,j,hi,hj,hne,?_⟩
    rw [hs]
    cases hv : verdict (s j) j with
    | false => exact False.elim (h ⟨j,hj,hv⟩)
    | true => rfl

theorem chronological_suffix (delta : Nat → Bool → Nat) (s : Nat)
    (p r u : List Bool) (h : p.foldl delta s = r.foldl delta s) :
    (p ++ u).foldl delta s = (r ++ u).foldl delta s := by
  simp only [List.foldl_append]
  rw [h]

#print axioms bound_nodup
#print axioms collision
#print axioms fooling_set_error
#print axioms chronological_suffix

end A1282
