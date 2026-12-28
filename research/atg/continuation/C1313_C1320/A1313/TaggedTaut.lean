import PaperII
namespace A1313
open ATG.PaperII

def tagClause (i : Nat) (b : Bool) : List Literal :=
  [⟨i,b⟩,⟨i,!b⟩]

def tagged (a : Word) : CNF :=
  (List.range a.length).map (fun i => tagClause i (a.getD i false)) ++ [tagClause a.length true]

theorem tagged_width (a : Word) : formulaWidth (tagged a) = a.length+1 := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro c hc l hl
    simp only [tagged,List.mem_append,List.mem_singleton,List.mem_map] at hc
    rcases hc with ⟨i,hi,rfl⟩ | rfl
    · have hh := List.mem_range.mp hi
      simp [tagClause] at hl
      rcases hl with rfl | rfl <;> change i+1 ≤ a.length+1 <;> omega
    · simp [tagClause] at hl
      rcases hl with rfl | rfl <;> change a.length+1 ≤ a.length+1 <;> omega
  · have hc : tagClause a.length true ∈ tagged a := by simp [tagged]
    have hl : (⟨a.length,true⟩ : Literal) ∈ tagClause a.length true := by simp [tagClause]
    have hh := Selector.literal_lt_width hc hl
    change a.length < formulaWidth (tagged a) at hh
    omega

theorem zero_valid_clause (n i : Nat) (b : Bool) (hi : i<n) :
    ∃ l ∈ tagClause i b, litTrue (List.replicate n false) l = true := by
  have hget : (List.replicate n false)[i]? = some false := by
    simp [List.getElem?_eq_getElem (show i < (List.replicate n false).length by simpa using hi)]
  cases b
  · exact ⟨⟨i,false⟩,by simp [tagClause],by simp [litTrue,hget]⟩
  · exact ⟨⟨i,false⟩,by simp [tagClause],by simp [litTrue,hget]⟩

theorem tagged_zero (a : Word) :
    RawParser.verify (encodeCNF (tagged a)) (List.replicate (a.length+1) false ++ [true]) = true := by
  apply (RawParser.verify_iff _ _).mpr
  refine ⟨List.replicate (a.length+1) false,rfl,tagged a,rfl,?_⟩
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨by simp [tagged_width],?_⟩
  intro c hc
  simp only [tagged,List.mem_append,List.mem_singleton,List.mem_map] at hc
  rcases hc with ⟨i,hi,rfl⟩ | rfl
  · exact zero_valid_clause _ _ _ (by have hh := List.mem_range.mp hi; omega)
  · exact zero_valid_clause _ _ _ (by omega)

theorem tagged_clause_at (a : Word) (i : Nat) (h : i<a.length) :
    (tagged a)[i]'(by simp [tagged]; omega) = tagClause i (a.getD i false) := by
  unfold tagged
  rw [List.getElem_append_left (by simpa using h)]
  simp [List.getElem_map,List.getElem_range]

theorem tagged_distinct_at (a b : Word) (i : Nat)
    (ha : i<a.length) (hb : i<b.length)
    (hne : a.getD i false ≠ b.getD i false) :
    encodeCNF (tagged a) ≠ encodeCNF (tagged b) := by
  intro h
  have he := RawParser.formula_encoding_injective h
  have hh := congrArg (fun l : CNF => l[i]?) he
  change (tagged a)[i]? = (tagged b)[i]? at hh
  rw [List.getElem?_eq_getElem (by simp [tagged]; omega),
      List.getElem?_eq_getElem (by simp [tagged]; omega),
      tagged_clause_at a i ha, tagged_clause_at b i hb] at hh
  simp [tagClause] at hh
  exact hne hh

#print axioms tagged_width
#print axioms tagged_zero
#print axioms tagged_clause_at
#print axioms tagged_distinct_at

end A1313
