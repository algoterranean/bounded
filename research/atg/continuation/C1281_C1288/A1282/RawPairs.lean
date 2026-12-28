import PaperII

namespace A1282
open ATG.PaperII

def units (a : Word) : CNF :=
  (List.range a.length).map (fun i => [⟨i,a.getD i false⟩])

def body (a : Word) : Word := ((units a).map encodeClause).flatten

theorem marked_pair (a b : Word) :
    body a ++ body b ++ [true] = encodeCNF (units a ++ units b) := by
  simp [body,encodeCNF,List.map_append,List.flatten_append]

theorem diagonal_width (a : Word) : formulaWidth (units a ++ units a) = a.length := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro c hc l hl
    have hc' : c ∈ units a := by simpa using hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc'
    simp at hl
    subst l
    exact Nat.succ_le_of_lt (List.mem_range.mp hi)
  · by_cases h : a.length = 0
    · omega
    · let i := a.length - 1
      have hi : i < a.length := by dsimp [i]; omega
      have hc : [⟨i,a.getD i false⟩] ∈ units a ++ units a := by
        simp only [List.mem_append,or_self,units,List.mem_map]
        exact ⟨i,List.mem_range.mpr hi,rfl⟩
      have hl := Selector.literal_lt_width hc (show (⟨i,a.getD i false⟩ : Literal) ∈ [⟨i,a.getD i false⟩] by simp)
      dsimp [i] at hl
      omega

theorem diagonal_semantic (a : Word) : semanticVerify (units a ++ units a) a = true := by
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨(diagonal_width a).symm,?_⟩
  intro c hc
  have hc' : c ∈ units a := by simpa using hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc'
  have hii : i < a.length := List.mem_range.mp hi
  refine ⟨⟨i,a.getD i false⟩,by simp,?_⟩
  simp [litTrue,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hii]

theorem diagonal_valid (a : Word) :
    RawParser.verify (body a ++ body a ++ [true]) (a ++ [true]) = true := by
  rw [marked_pair]
  exact (RawParser.verify_iff _ _).mpr ⟨a,rfl,units a ++ units a,rfl,diagonal_semantic a⟩

theorem distinct_unit_conflict (a b w : Word) (i : Nat)
    (hia : i < a.length) (hib : i < b.length)
    (hd : a.getD i false ≠ b.getD i false) :
    RawParser.verify (body a ++ body b ++ [true]) w ≠ true := by
  intro hv
  rw [marked_pair] at hv
  obtain ⟨bits,_,f,hf,hs⟩ := (RawParser.verify_iff _ _).mp hv
  have he : f = units a ++ units b := RawParser.formula_encoding_injective hf
  subst f
  have ht := (Selector.semantic_iff _ _).mp hs
  have ha : [⟨i,a.getD i false⟩] ∈ units a ++ units b := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hia,rfl⟩
  have hb : [⟨i,b.getD i false⟩] ∈ units a ++ units b := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hib,rfl⟩
  obtain ⟨la,hla,hva⟩ := ht.2 _ ha
  obtain ⟨lb,hlb,hvb⟩ := ht.2 _ hb
  simp at hla hlb
  subst la
  subst lb
  unfold litTrue at hva hvb
  cases h : bits[i]? with
  | none => simp [h] at hva
  | some z =>
    simp [h] at hva hvb
    exact hd (hva.symm.trans hvb)

#print axioms marked_pair
#print axioms diagonal_width
#print axioms diagonal_semantic
#print axioms diagonal_valid
#print axioms distinct_unit_conflict
end A1282
