import PaperIIIGraphHallStandard
import PaperIIIGraphKonigSyntax
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem finite_deficiency {t m : Nat} (hm:0<m) (N : Fin t→Finset (Fin m)) :
    ∃ S D : Finset (Fin t), ∃ f : Fin t→Fin m,
      S.card≥(S.biUnion N).card∧D.card=t-S.card+(S.biUnion N).card∧
      (∀ u∈D,f u∈N u)∧(∀ u∈D,∀ v∈D,f u=f v→u=v) := by
  classical
  obtain ⟨S',_,hMax⟩:=Finset.exists_max_image (Finset.univ : Finset (Finset (Fin t)))
    (fun S=>S.card-(S.biUnion N).card) ⟨∅,Finset.mem_univ _⟩
  let d:=S'.card-(S'.biUnion N).card
  let S:=if d=0 then ∅ else S'
  have hS:S.card≥(S.biUnion N).card:=by
    by_cases h:d=0
    · simp [S,h]
    · simp only [S,if_neg h]
      unfold d at h
      omega
  have hd:d=S.card-(S.biUnion N).card:=by
    by_cases h:d=0 <;> simp [S,h,d]
  let R : Fin t→Finset (Sum (Fin m) (Fin d)) := fun i=>
    (N i).image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image Sum.inr
  have hHall:∀ U : Finset (Fin t),U.card≤(U.biUnion R).card:=by
    intro U
    by_cases hU:U.Nonempty
    · obtain ⟨u,hu⟩:=hU
      let X:Finset (Sum (Fin m) (Fin d)) := (U.biUnion N).image Sum.inl
      let Y:Finset (Sum (Fin m) (Fin d)) := (Finset.univ : Finset (Fin d)).image Sum.inr
      have hDis:Disjoint X Y:=by
        rw [Finset.disjoint_left]
        intro z hz hw
        obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hz
        obtain ⟨w,_,hW⟩:=Finset.mem_image.mp hw
        cases hW
      have hSub:X∪Y⊆U.biUnion R:=by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
          obtain ⟨i,hi,hI⟩:=Finset.mem_biUnion.mp hv
          exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hI,rfl⟩)⟩
        · obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
          exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)⟩
      have hX:X.card=(U.biUnion N).card:=Finset.card_image_of_injective _ Sum.inl_injective
      have hY:Y.card=d:=by simp [Y,Finset.card_image_of_injective _ Sum.inr_injective]
      have hC:=Finset.card_le_card hSub
      rw [Finset.card_union_of_disjoint hDis,hX,hY] at hC
      have hD:=hMax U (Finset.mem_univ _)
      change U.card-(U.biUnion N).card≤d at hD
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  obtain ⟨g,hg,hG⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' R).mp hHall
  let Good:Finset (Fin t):=Finset.univ.filter (fun i=>∃ v,g i=Sum.inl v)
  have hBad:Goodᶜ.card≤d:=by
    let pick : ↥(Goodᶜ) → Fin d := fun i=>match h:g i.val with
      | Sum.inl v=>False.elim (by
          have hn:i.val∉Good:=Finset.mem_compl.mp i.property
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,h⟩))
      | Sum.inr v=>v
    have hEq (i:↥(Goodᶜ)):g i.val=Sum.inr (pick i):=by
      unfold pick
      split
      · rename_i v hv
        have hn:i.val∉Good:=Finset.mem_compl.mp i.property
        exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv⟩))
      · assumption
    have hInject:Function.Injective pick:=by
      intro u v he
      exact Subtype.ext (hg ((hEq u).trans (by rw [he,←hEq v])))
    have H:=Fintype.card_le_of_injective pick hInject
    rw [Fintype.card_coe,Fintype.card_fin] at H
    exact H
  have hSize:t-d≤Good.card:=by
    rw [Finset.card_compl,Fintype.card_fin] at hBad
    omega
  have hK:t-S.card+(S.biUnion N).card≤Good.card:=by
    have hSt:S.card≤t:=by simpa using Finset.card_le_univ S
    omega
  obtain ⟨D,hD,hCard⟩:=Finset.exists_subset_card_eq hK
  let f : Fin t→Fin m:=fun i=>match g i with
    | Sum.inl v=>v
    | Sum.inr _=>⟨0,hm⟩
  refine ⟨S,D,f,hS,hCard,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv⟩:=(Finset.mem_filter.mp (hD hu)).2
    have h:=hG u
    rw [hv] at h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h
      have hz':z=v:=Sum.inl.inj he
      subst z
      simpa [f,hv]
    · obtain ⟨z,_,he⟩:=Finset.mem_image.mp h
      cases he
  · intro u hu v hv he
    obtain ⟨a,ha⟩:=(Finset.mem_filter.mp (hD hu)).2
    obtain ⟨b,hb⟩:=(Finset.mem_filter.mp (hD hv)).2
    have hEq:a=b:=by simpa [f,ha,hb] using he
    exact hg (ha.trans (by rw [hEq,←hb]))

#print axioms finite_deficiency
end
end PaperIII.GraphCert
