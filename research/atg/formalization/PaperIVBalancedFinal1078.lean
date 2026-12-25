import PaperIVBalancedSize1078

/-! The canonical deduplicated compiler is also fully surjective on
coordinate-only points (not merely unique when the source exists). -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint

variable {n m : Nat}

theorem canonical_recover (R : System (Fin n) m) (W : Var R→Var R→Bool)
    (hW : CoordinatePoint (canonicalRows R) W) :
    SourcePoint R (recoverSource W) ∧ W=outer (pull (recoverSource W)) := by
  obtain ⟨he,hp⟩:=coordinate_factor _ W hW
  exact ⟨project_literal R (List.finRange m) (rootList n) (copies R)
      List.mem_finRange (rootList_covers n) (copies_cover R) _ hp,
    he.trans (congrArg outer (literal_coherence R (List.finRange m) (rootList n) (copies R)
      (rootList_covers n) (copies_cover R) _ hp))⟩

theorem canonical_totality (R : System (Fin n) m) :
    (∃ x,SourcePoint R x) ↔ ∃ W,CoordinatePoint (canonicalRows R) W := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨W,⟨hW,_⟩,_⟩:=(canonical_unique R x).mp hx
    exact ⟨W,hW⟩
  · rintro ⟨W,hW⟩
    exact ⟨recoverSource W,(canonical_recover R W hW).1⟩

theorem canonical_distinct_row_support_exact (R : System (Fin n) m) (r : Fin m) :
    (rowSupport (sourceRow R r)).card=(supportList R r).length := by
  have hforward:=source_support_le R r
  apply Nat.le_antisymm hforward
  rw [←List.toFinset_card_of_nodup (support_nodup R r)]
  have hs (a : Fin n) :
      a∈supportList R r → ∃ v∈rowSupport (sourceRow R r), origin v=a := by
    intro ha
    simp only [supportList,List.mem_filter,List.mem_finRange,true_and] at ha
    obtain ⟨j,hj,h⟩:=List.any_eq_true.mp ha
    cases he : R r j with
    | none => simp [he] at h
    | some e =>
      rcases e with ⟨u,w⟩
      have hm : ∃ v q : Copy R, lifted R r j=some (.inr v,.inr q) ∧
          origin (.inr v)=u ∧ origin (.inr q)=w := by
        unfold lifted
        split <;> simp_all
        rename_i a b h'
        have hh : a=u ∧ b=w:=by simpa [he] using h'
        rcases hh with ⟨rfl,rfl⟩
        exact ⟨rfl,⟨(copy_mem_iff R r b).mpr (support_endpoint R r j a b h').2,rfl⟩⟩
      obtain ⟨v,q,hl,hv,hq⟩:=hm
      have hm' : (Sum.inr v,Sum.inr q)∈sourceRow R r :=
        List.mem_filterMap.mpr ⟨j,hj,hl⟩
      simp [he,touches] at h
      rcases h with h|h
      · exact ⟨.inr v,(mem_rowSupport _ _).mpr ⟨_,hm',Or.inl rfl⟩,hv.trans h⟩
      · exact ⟨.inr q,(mem_rowSupport _ _).mpr ⟨_,hm',Or.inr rfl⟩,hq.trans h⟩
  have hsubset : (supportList R r).toFinset ⊆ (rowSupport (sourceRow R r)).image origin := by
    intro a ha
    obtain ⟨v,hv,he⟩:=hs a (List.mem_toFinset.mp ha)
    exact Finset.mem_image.mpr ⟨v,hv,he⟩
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

end ATG.PaperIVBalanced1078
