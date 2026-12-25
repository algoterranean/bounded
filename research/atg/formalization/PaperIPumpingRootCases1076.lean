import PaperIPumpingRootLabel1076

namespace ATG.PaperIPumpingRootCases1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyLinks1076 ATG.PaperIPumpingFieldMerge1076
open ATG.PaperIPumpingCopyOrder1076 ATG.PaperIPumpingCopyLabels1076
open ATG.PaperIPumpingRootLabel1076 ATG.PaperIPumpingPartition1075 ATG.PaperIPumpingBoundary1076 PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem root_origin_cases {q n h:M.Num}{P X T B:M.Str}(HC:Check M q n h P X T B)
    (R:RUN M)(D:Masks M h)(k a b lo hi lo' hi' common:M.Num)(O S L:M.Str)
    (ha:strict M a h)(hb:strict M b h)(hab:strict M a b)
    (hA:Span M (capM M q n h) P a lo hi)(hB:Span M (capM M q n h) P b lo' hi')
    (hLA:Label M (capM M q n h) P a common)(hLB:Label M (capM M q n h) P b common)
    (hOut:∀ r,strict M r h → (M.bit r D.out.X↔Outside M (capM M q n h) P lo hi r))
    (hCtx:∀ r,strict M r h → (M.bit r D.ctx.X↔Middle M (capM M q n h) P lo hi lo' hi' r))
    (hIn:∀ r,strict M r h → (M.bit r D.inn.X↔Inside M (capM M q n h) P lo' hi' r))
    (hO:OriginTable M D k O):
    (a≠M.zero∧M.bit (originIdx M M.zero M.zero M.zero M.zero) O)∨
    (a=M.zero∧k≠M.zero∧M.bit (originIdx M M.zero M.one M.zero a) O)∨
    (a=M.zero∧k=M.zero∧M.bit (originIdx M M.zero (nv M 2) M.zero b) O) := by
  have hz:strict M M.zero h:=nodes_positive F HV ss HC
  have hRoot:Label M (capM M q n h) P M.zero M.zero:=⟨F.B9 _,HC.2.2.2.1.1⟩
  by_cases ha0:a=M.zero
  · subst a
    have hLo:=field_unique' F HV ss HC ha 1 (by decide) hA.1 ⟨F.B9 _,HC.2.2.2.1.2.1⟩
    have hHi:=field_unique' F HV ss HC ha 2 (by decide) hA.2 ⟨(ATG.PaperIPumpingSpan1073.span_bounds M HV ss q n h).1,HC.2.2.2.1.2.2.1⟩
    -- derive the outside mask empty from the root span 0..n.
    have hCommon:=field_unique' F HV ss HC ha 0 (by decide) hLA hRoot
    have hLB0:Label M (capM M q n h) P b M.zero:=hCommon ▸ hLB
    have hNone:∀ r,strict M r h → ¬M.bit r D.out.X := by
      intro r hr hbit
      obtain ⟨i,e,hS,_,hen⟩:=span_exists F HV ss HC hr
      exact (hOut r hr).mp hbit ⟨i,e,hS,hLo.symm ▸ F.B9 _,hHi.symm ▸ hen⟩
    by_cases hk:k=M.zero
    · subst k
      have hv:nodeLegal D M.zero (.inside b):=⟨hb,(hIn b hb).mpr ⟨lo',hi',hB,le_refl F _,le_refl F _⟩⟩
      obtain ⟨hN,hT⟩:=first_slot_zero F HV ss D M.zero (.inside b) hv (by
        intro w hw hn
        cases w with
        | outside r=>exact False.elim (hNone r hw.1 hw.2)
        | context j r=>exact False.elim (hw.1.2 (F.B7 _ _ hw.1.1 (F.B9 _)))
        | inside r=>
          have hle:=inside_index F HV ss HC R b r lo' hi' hb hw.1 hB ((hIn r hw.1).mp hw.2)
          exact ⟨hle,fun he=>hn (congrArg Slot.inside he.symm)⟩)
      have hOrg:Origin M D M.zero M.zero (nv M 2) M.zero b:=Or.inr (Or.inr ⟨rfl,rfl,hv,hT⟩)
      exact Or.inr (Or.inr ⟨rfl,rfl,(hO _ _ _ _).mpr ⟨hN,le_refl F _,F.B9 _,hb,hOrg⟩⟩)
    · have hk':strict M M.zero k:=⟨F.B9 _,Ne.symm hk⟩
      have hNot:¬Inside M (capM M q n h) P lo' hi' M.zero:=by
        intro hI
        have hl:=inside_index F HV ss HC R b M.zero lo' hi' hb ha hB hI
        exact hab.2 (F.B7 _ _ hab.1 hl)
      have hv:nodeLegal D k (.context M.zero M.zero):=
        ⟨hk',ha,(hCtx M.zero ha).mpr ⟨⟨lo,hi,hA,le_refl F _,le_refl F _⟩,hNot⟩⟩
      obtain ⟨hN,hT⟩:=first_slot_zero F HV ss D k (.context M.zero M.zero) hv (by
        intro w hw hn
        cases w with
        | outside r=>exact False.elim (hNone r hw.1 hw.2)
        | context j r=>
          by_cases hj:j=M.zero
          · subst j
            exact Or.inr ⟨rfl,F.B9 _,fun he=>hn (congrArg (Slot.context M.zero) he.symm)⟩
          · exact Or.inl ⟨F.B9 _,Ne.symm hj⟩
        | inside r=>trivial)
      have hOrg:Origin M D k M.zero M.one M.zero M.zero:=Or.inr (Or.inl ⟨rfl,hv,hT⟩)
      have h12:M.le M.one (nv M 2):=by rw [←nv_one F HV ss];exact nv_le F 1 2 (by decide)
      exact Or.inr (Or.inl ⟨rfl,hk,(hO _ _ _ _).mpr ⟨hN,h12,F.B9 _,ha,hOrg⟩⟩)
  · have hNot:Outside M (capM M q n h) P lo hi M.zero:=by
      intro hI
      have hl:=inside_index F HV ss HC R a M.zero lo hi ha hz hA hI
      exact ha0 (F.B7 _ _ hl (F.B9 _))
    have hv:nodeLegal D k (.outside M.zero):=⟨hz,(hOut M.zero hz).mpr hNot⟩
    obtain ⟨hN,hT⟩:=first_slot_zero F HV ss D k (.outside M.zero) hv (by
      intro w hw hn
      cases w with
      | outside r=>exact ⟨F.B9 _,fun he=>hn (congrArg Slot.outside he.symm)⟩
      | context j r=>trivial
      | inside r=>trivial)
    have hOrg:Origin M D k M.zero M.zero M.zero M.zero:=Or.inl ⟨rfl,rfl,hv,hT⟩
    exact Or.inl ⟨ha0,(hO _ _ _ _).mpr ⟨hN,F.B9 _,F.B9 _,hz,hOrg⟩⟩

#print axioms root_origin_cases
end
end ATG.PaperIPumpingRootCases1076
