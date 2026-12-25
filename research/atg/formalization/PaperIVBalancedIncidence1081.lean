import PaperIVBalancedPacked1080
import PaperIVBalancedUnique1080

/-! Exact incidence of the actual packed finite row system. A coefficient
slot refers to a coordinate iff the corresponding original polynomial
contains that coordinate in an actual monomial. Distinct row indices
are counted even if their polynomial texts coincide. -/
namespace ATG.PaperIVBalanced1081
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 PaperIVBalanced1080
variable {n m : Nat}

def Appears {d q : Nat} (S : System (Fin d) q) (r : Fin q) (u : Fin d) : Prop :=
  ∃ t : Fin 3, ∃ v : Fin d, S r t=some (u,v) ∨ S r t=some (v,u)

theorem packed_appears (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3)
    (r : Fin (PaperIVBalanced1078.canonicalRows R).length) (i : Fin (coordinateList R).length) :
    Appears (packedSystem R) r i ↔
      coordinateAt R i∈rowSupport ((PaperIVBalanced1078.canonicalRows R)[r.val]'r.isLt) := by
  let p:Polynomial (Var R):=(PaperIVBalanced1078.canonicalRows R)[r.val]'r.isLt
  have hp : p.length≤3 := ((canonical_sparsity R hs).2 _ (List.getElem_mem r.isLt)).1
  constructor
  · rintro ⟨t,v,h⟩
    have hh : indexedPoly (coordinateIndex R) p t=some (i,v) ∨
        indexedPoly (coordinateIndex R) p t=some (v,i) := h
    cases he : p[t.val]? with
    | none=>simp [indexedPoly,he] at hh
    | some q=>
      have hm : q∈p:=List.mem_iff_getElem?.mpr ⟨t.val,he⟩
      rcases q with ⟨a,b⟩
      simp [indexedPoly,he] at hh
      apply (mem_rowSupport p _).mpr
      refine ⟨(a,b),hm,?_⟩
      rcases hh with hh|hh
      · left
        have ha := congrArg (coordinateAt R) hh.1
        simpa [coordinateAt_index] using ha
      · right
        have hb := congrArg (coordinateAt R) hh.2
        simpa [coordinateAt_index] using hb
  · intro h
    obtain ⟨q,hq,ha|ha⟩:=(mem_rowSupport p _).mp h
    all_goals
      obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hq
      let t : Fin 3 := ⟨j,by omega⟩
      have hh : p[t.val]?=some q:=by rw [List.getElem?_eq_getElem hj,he]
      rcases q with ⟨a,b⟩
      have he' : indexedPoly (coordinateIndex R) p t=some (coordinateIndex R a,coordinateIndex R b) := by simp [indexedPoly,hh]
    · refine ⟨t,coordinateIndex R b,Or.inl ?_⟩
      change indexedPoly (coordinateIndex R) p t=_
      change a=coordinateAt R i at ha
      rw [he',ha,coordinateIndex_at]
    · refine ⟨t,coordinateIndex R a,Or.inr ?_⟩
      change indexedPoly (coordinateIndex R) p t=_
      change b=coordinateAt R i at ha
      rw [he',ha,coordinateIndex_at]

theorem support_touch {β : Type*} [DecidableEq β] (p : Polynomial β) (v : β) :
    v∈rowSupport p ↔ rowTouches v p=true := by
  rw [mem_rowSupport]
  simp [rowTouches,touches,List.any_eq_true]

theorem four_not_in_card_three {α : Type*} [DecidableEq α] (S : Finset α) (hs : S.card≤3)
    (a b c d : α) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) : False := by
  have hsubset : ({a,b,c,d}:Finset α)⊆S := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have hcard : ({a,b,c,d}:Finset α).card=4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab,hac,had]),Finset.card_insert_of_notMem (by simp [hbc,hbd]),
      Finset.card_insert_of_notMem (by simp [hcd])]
    simp
  have hh:=Finset.card_le_card hsubset
  omega

theorem packed_no_four_variables (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3)
    (r : Fin (PaperIVBalanced1078.canonicalRows R).length)
    (a b c d : Fin (coordinateList R).length)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (ha : Appears (packedSystem R) r a) (hb : Appears (packedSystem R) r b)
    (hc : Appears (packedSystem R) r c) (hd : Appears (packedSystem R) r d) : False := by
  have hinj : Function.Injective (coordinateAt R) := fun a b h=>by
    have e:=congrArg (coordinateIndex R) h
    simpa only [coordinateIndex_at] using e
  exact four_not_in_card_three _ ((canonical_sparsity R hs).2 _ (List.getElem_mem r.isLt)).2
    _ _ _ _ (fun h=>hab (hinj h)) (fun h=>hac (hinj h)) (fun h=>had (hinj h)) (fun h=>hbc (hinj h)) (fun h=>hbd (hinj h)) (fun h=>hcd (hinj h))
    ((packed_appears R hs r a).mp ha) ((packed_appears R hs r b).mp hb)
    ((packed_appears R hs r c).mp hc) ((packed_appears R hs r d).mp hd)

def touchedRows {β : Type*} [DecidableEq β] (p : List (Polynomial β)) (v : β) : Finset (Fin p.length) :=
  ((List.finRange p.length).filter (fun i=>rowTouches v (p[i.val]'i.isLt))).toFinset

theorem touchedRows_card {β : Type*} [DecidableEq β] (p : List (Polynomial β)) (v : β) :
    (touchedRows p v).card=rowIncidence v p := by
  rw [touchedRows,List.toFinset_card_of_nodup ((List.nodup_finRange p.length).filter _)]
  rw [←List.countP_eq_length_filter]
  have he : List.countP (fun i : Fin p.length=>rowTouches v p[i.val]) (List.finRange p.length)=
      List.countP (rowTouches v) ((List.finRange p.length).map (fun i=>p[i.val])) :=
    (List.countP_map (p:=rowTouches v) (f:=fun i : Fin p.length=>p[i.val]) (l:=List.finRange p.length)).symm
  rw [he,List.map_getElem_finRange]
  rfl

theorem touchedRows_mem {β : Type*} [DecidableEq β] (p : List (Polynomial β)) (v : β) (i : Fin p.length) :
    i∈touchedRows p v ↔ rowTouches v (p[i.val]'i.isLt)=true := by
  simp [touchedRows]

theorem packed_no_four_rows (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3)
    (i : Fin (coordinateList R).length) (a b c d : Fin (PaperIVBalanced1078.canonicalRows R).length)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (ha : Appears (packedSystem R) a i) (hb : Appears (packedSystem R) b i)
    (hc : Appears (packedSystem R) c i) (hd : Appears (packedSystem R) d i) : False := by
  let p:=PaperIVBalanced1078.canonicalRows R
  let v:=coordinateAt R i
  have hcard : (touchedRows p v).card≤3 := by
    rw [touchedRows_card]
    exact (canonical_sparsity R hs).1 v
  apply four_not_in_card_three (touchedRows p v) hcard a b c d hab hac had hbc hbd hcd
  all_goals rw [touchedRows_mem,←support_touch,←packed_appears R hs]
  all_goals assumption
end ATG.PaperIVBalanced1081
