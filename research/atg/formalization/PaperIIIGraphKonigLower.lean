import PaperIIIGraphKonigCover
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def rightMemberFormula : Formula := memberF (tagWidthF (free 1)) (free 2) (rightTagF (free 0)) 0 0

theorem right_member_sem (M : Model) (u t k : M.Num) (C : M.Str) :
    Eval M (push u (pairEnv t k)) (fun _=>C) rightMemberFormula↔
      Member M (coverWidth M t) k (rightTag M u) C := by
  simp only [rightMemberFormula,memberF,Member,tagWidthF,rightTagF,rightTag,coverWidth,
    existsN,PaperI.NativeFormula.and,lt,atRow,addr,bit,free,succ,one,zero,targetF,vertexF,target,vertex,
    nv,ATGPaperIIIModEntail.numValue,suc,row,strict,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,mul,add]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem max_right_member {t k u : M.Num} {C : M.Str} (hu:strict M u t)
    (hU:Member M (coverWidth M t) k (rightTag M u) C) :
    ∃ v,strict M v t∧Member M (coverWidth M t) k (rightTag M v) C∧
      ∀ w,strict M w t→Member M (coverWidth M t) k (rightTag M w) C→M.le w v := by
  obtain ⟨Y,hL,hRows⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B rightMemberFormula
    (pairEnv t k) (fun _=>C) t
  have hBit:M.bit u Y:=(hRows _ hu).mpr ((right_member_sem _ _ _ _ _).mpr hU)
  have hLen0:M.length Y≠M.zero:=fun e=>(F.L1 _ _ hBit).2 (F.B7 _ _ (e ▸ (F.L1 _ _ hBit).1) (by rw [e];exact F.B9 _))
  obtain ⟨v,hv,he⟩:=F.B12 (M.length Y) hLen0
  have hV:=F.L2 v Y he
  have hv':strict M v t:=strict_le_trans F B S _ _ _ (F.L1 _ _ hV) hL
  refine ⟨v,hv',(right_member_sem _ _ _ _ _).mp ((hRows _ hv').mp hV),?_⟩
  intro w hw hW
  have hB:=(hRows _ hw).mpr ((right_member_sem _ _ _ _ _).mpr hW)
  have hW':=F.L1 _ _ hB
  rw [←he] at hW'
  exact (F.B11 _ _).mpr hW'

theorem residue_cover_lower {h n k : M.Num} {X E C : M.Str}
    (K : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v E↔MatchRel M h n X u v))
    (hC:Cover M (target M h n) k E C) :
    M.le (target M h n) k := by
  let t:=target M h n
  have hT:strict M M.zero t:=by
    simpa only [vertex_zero F B S] using vertex_bound F B S h n M.zero M.zero (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩
  obtain ⟨d,hd,he⟩:=F.B12 t (Ne.symm hT.2)
  have hId:∀ u,strict M M.zero u→strict M u t→ row M (suc M t) u u E := by
    intro u hu hU
    exact (K _ _ ((F.B11 _ _).mp hU.1) ((F.B11 _ _).mp hU.1)).mpr (Or.inl ⟨Ne.symm hu.2,rfl⟩)
  obtain ⟨V,hV,hIn,hSel⟩:=cover_select_internal F B S he hC hId
  have hdk:=ordered_in_length F B S hV hC.1 hIn
  by_contra hBad
  have hdK:strict M k t:=⟨(F.B10 _ _).resolve_right hBad,fun e=>hBad (e ▸ le_refl F _)⟩
  rw [←he] at hdK
  have hkd: k=d:=F.B7 _ _ ((F.B11 _ _).mpr hdK) hdk
  subst k
  have hBack:=ordered_equal_members F B S hV hC.1 hIn
  have noLeft0:¬Member M (coverWidth M t) d (leftTag M M.zero) C := by
    intro hB
    obtain ⟨i,hi,hI⟩:=hBack _ (left_tag_bound F B S _ _ (F.B9 _)) hB
    rcases (hSel _ _ hi (left_tag_bound F B S _ _ (F.B9 _))).mp hI with ⟨he',_⟩|⟨he',_⟩
    · exact F.B1 _ (same_tag_left F B S he').symm
    · exact tags_distinct F B S _ _ he'
  have noRightT:¬Member M (coverWidth M t) d (rightTag M t) C := by
    intro hB
    obtain ⟨i,hi,hI⟩:=hBack _ (right_tag_bound F B S _ _ (le_refl F _)) hB
    rcases (hSel _ _ hi (right_tag_bound F B S _ _ (le_refl F _))).mp hI with ⟨he',_⟩|⟨he',_⟩
    · exact tags_distinct F B S _ _ he'.symm
    · have hEq:=same_tag_right F B S he'
      rw [←he] at hEq
      exact hi.2 (F.B2 _ _ hEq).symm
  have rightNoLeft : ∀ u, M.le u t→Member M (coverWidth M t) d (rightTag M u) C→
      ¬Member M (coverWidth M t) d (leftTag M u) C := by
    intro u hu hR hL
    obtain ⟨i,hi,hI⟩:=hBack _ (right_tag_bound F B S _ _ hu) hR
    rcases (hSel _ _ hi (right_tag_bound F B S _ _ hu)).mp hI with ⟨he',_⟩|⟨he',hN⟩
    · exact tags_distinct F B S _ _ he'.symm
    · have heU:=same_tag_right F B S he'
      exact hN (heU ▸ hL)
  obtain ⟨u,hPos,hu,hE⟩:=residue_outgoing F B S h n M.zero X hT
  have hU:Member M (coverWidth M t) d (rightTag M u) C :=
    (hC.2 _ _ hT hPos hu ((K _ _ ((F.B11 _ _).mp hT.1) ((F.B11 _ _).mp hu)).mpr (Or.inr hE))).resolve_left noLeft0
  have hu':strict M u t:=⟨hu,fun e=>noRightT (e ▸ hU)⟩
  obtain ⟨v,hv,hV,hMax⟩:=max_right_member F B S hu' hU
  obtain ⟨w,hvw,hw,hE'⟩:=residue_outgoing F B S h n v X hv
  have hwP:strict M M.zero w:=le_strict_trans F B S _ _ _ (F.B9 _) hvw
  have hW:Member M (coverWidth M t) d (rightTag M w) C :=
    (hC.2 _ _ hv hwP hw ((K _ _ ((F.B11 _ _).mp hv.1) ((F.B11 _ _).mp hw)).mpr (Or.inr hE'))).resolve_left (rightNoLeft _ hv.1 hV)
  have hw':strict M w t:=⟨hw,fun e=>noRightT (e ▸ hW)⟩
  exact hvw.2 (F.B7 _ _ hvw.1 (hMax w hw' hW))

#print axioms right_member_sem
#print axioms max_right_member
#print axioms residue_cover_lower
end
end PaperIII.GraphCert
