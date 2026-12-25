import PaperIPumpingBoundary1076
import PaperIPumpingCopyLinkOrder1076

namespace ATG.PaperIPumpingEdgeExist1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingSpan1073 PaperI.RelDFA ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingPartition1075
open ATG.PaperIPumpingBoundary1076 ATG.PaperIPumpingAncestorStrict1076
open ATG.PaperIPumpingCopyOrigin1075 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingCopyLinks1076

structure MasksExact (M : Model) (C h : M.Num) (P : M.Str) (D : Masks M h)
    (lo hi lo' hi' : M.Num) : Prop where
  out : ∀ r,strict M r h → (M.bit r D.out.X ↔ Outside M C P lo hi r)
  ctx : ∀ r,strict M r h → (M.bit r D.ctx.X ↔ Middle M C P lo hi lo' hi' r)
  inn : ∀ r,strict M r h → (M.bit r D.inn.X ↔ Inside M C P lo' hi' r)

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem old_child_parent (r d f : M.Num) (hr : strict M r N) (hd : strict M d N)
    (hf : f=nv M 4∨f=nv M 5) (hb : pbit M P r 6 M.one)
    (hF : M.bit (idxM M r f d) P) :
    strict M r d∧Parent M (capM M q n N) P d r := by
  have hc := (span_bounds M HV S q n N).2.2
  rcases leaf_or_fork F HV S HC hr with hLeaf|⟨i,k,l,s,t,hFork,hrl,hrs,hne,hLS,hRS,hLP,hRP⟩
  · have hOneC := le_trans F HV S _ _ _ (one_le_positive F HV S _ HC.1) (span_bounds M HV S q n N).1
    exact False.elim ((one_positive F HV S).2 (field_unique' F HV S HC hr 6 (by decide) hLeaf ⟨hOneC,hb⟩))
  · rcases hf with rfl|rfl
    · have he := field_unique' F HV S HC hr 4 (by decide) ⟨le_trans F HV S _ _ _ hd.1 hc,hF⟩ hFork.2.2.1
      subst l
      exact ⟨hrl,Or.inr ⟨(fun hz=>by subst d; exact hrl.2 (F.B7 _ _ hrl.1 (F.B9 _))),hLP⟩⟩
    · have he := field_unique' F HV S HC hr 5 (by decide) ⟨le_trans F HV S _ _ _ hd.1 hc,hF⟩ hFork.2.2.2.1
      subst s
      exact ⟨hrs,Or.inr ⟨(fun hz=>by subst d; exact hrs.2 (F.B7 _ _ hrs.1 (F.B9 _))),hRP⟩⟩

theorem outer_context (R : RUN M) (a b lo hi lo' hi' : M.Num)
    (ha : strict M a N) (hb : strict M b N) (hne : a≠b)
    (hA : Span M (capM M q n N) P a lo hi) (hB : Span M (capM M q n N) P b lo' hi')
    (hn : M.le lo lo'∧M.le hi' hi) :
    Middle M (capM M q n N) P lo hi lo' hi' a := by
  refine ⟨⟨lo,hi,hA,le_refl F _,le_refl F _⟩,?_⟩
  rintro ⟨i,k,hs,h1,h2⟩
  have he1 := field_unique' F HV S HC ha 1 (by decide) hs.1 hA.1
  have he2 := field_unique' F HV S HC ha 2 (by decide) hs.2 hA.2
  subst i; subst k
  have hlo := F.B7 _ _ hn.1 h1
  have hhi := F.B7 _ _ hn.2 h2
  subst lo'; subst hi'
  exact hne (span_eq_node F HV S HC R a b lo hi ha hb hA hB)

theorem route_destination (R : RUN M) (D : Masks M N) (k a b lo hi lo' hi' t tag j r d : M.Num)
    (ha : strict M a N) (hb : strict M b N) (hne : a≠b)
    (hA : Span M (capM M q n N) P a lo hi) (hB : Span M (capM M q n N) P b lo' hi')
    (hn : M.le lo lo'∧M.le hi' hi)
    (HM : MasksExact M (capM M q n N) N P D lo hi lo' hi')
    (hO : Origin M D k t tag j r)
    (hd : strict M d N) (hd0 : d≠M.zero)
    (hP : Parent M (capM M q n N) P d r) :
    ∃ v tag' j' r',strict M v (copySize M D.out.total D.ctx.total D.inn.total k) ∧
      M.le tag' (nv M 2) ∧ M.le j' k ∧ strict M r' N ∧ Origin M D k v tag' j' r' ∧
      Routed M k a b tag j d tag' j' r' := by
  have hTag1 : M.le M.one (nv M 2) := by rw [←nv_one F HV S]; exact nv_le F 1 2 (by decide)
  have hCtx : active D.ctx a := ⟨ha,(HM.ctx a ha).mpr (outer_context F HV S HC R a b lo hi lo' hi' ha hb hne hA hB hn)⟩
  have hInn : active D.inn b := ⟨hb,(HM.inn b hb).mpr ⟨lo',hi',hB,le_refl F _,le_refl F _⟩⟩
  have hroute := partition_routing F HV S HC R a b d r lo hi lo' hi' ha hb hd hd0 hA hB hn hne hP
  rcases hO with ⟨rfl,rfl,hR,hT⟩|⟨rfl,hR,hT⟩|⟨rfl,rfl,hR,hT⟩
  · have hOut := (HM.out r hR.1).mp hR.2
    rcases hroute.1 hOut with ⟨he,hI⟩|hO
    · subst d
      by_cases hk:k=M.zero
      · obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.inside b) hInn
        exact ⟨v,nv M 2,M.zero,b,hv,le_refl F _,F.B9 _,hb,Or.inr (Or.inr ⟨rfl,rfl,hInn,hT⟩),
          Or.inl ⟨rfl,Or.inr ⟨rfl,Or.inl ⟨hk,rfl,rfl,rfl⟩⟩⟩⟩
      · have h0 : strict M M.zero k := ⟨F.B9 _,Ne.symm hk⟩
        obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.context M.zero a) ⟨h0,hCtx⟩
        exact ⟨v,M.one,M.zero,a,hv,hTag1,F.B9 _,ha,Or.inr (Or.inl ⟨rfl,⟨h0,hCtx⟩,hT⟩),
          Or.inl ⟨rfl,Or.inr ⟨rfl,Or.inr ⟨hk,rfl,rfl,rfl⟩⟩⟩⟩
    · have hda : d≠a := by
        intro he; subst d; exact hO ⟨lo,hi,hA,le_refl F _,le_refl F _⟩
      have hD : active D.out d := ⟨hd,(HM.out d hd).mpr hO⟩
      obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.outside d) hD
      exact ⟨v,M.zero,M.zero,d,hv,F.B9 _,F.B9 _,hd,Or.inl ⟨rfl,rfl,hD,hT⟩,Or.inl ⟨rfl,Or.inl ⟨hda,rfl,rfl,rfl⟩⟩⟩
  · have hMid := (HM.ctx r hR.2.1).mp hR.2.2
    rcases hroute.2.1 hMid with ⟨he,hI⟩|hM
    · subst d
      have hs := suc_le_of_strict F _ _ hR.1
      by_cases hh:suc M j=k
      · obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.inside b) hInn
        exact ⟨v,nv M 2,M.zero,b,hv,le_refl F _,F.B9 _,hb,Or.inr (Or.inr ⟨rfl,rfl,hInn,hT⟩),
          Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,Or.inr ⟨hh,rfl,rfl,rfl⟩⟩⟩)⟩
      · have hsn : strict M (suc M j) k := ⟨hs,hh⟩
        obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.context (suc M j) a) ⟨hsn,hCtx⟩
        exact ⟨v,M.one,suc M j,a,hv,hTag1,hs,ha,Or.inr (Or.inl ⟨rfl,⟨hsn,hCtx⟩,hT⟩),
          Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,Or.inl ⟨hsn,rfl,rfl,rfl⟩⟩⟩)⟩
    · have hdb : d≠b := by
        intro he; subst d; exact hM.2 ⟨lo',hi',hB,le_refl F _,le_refl F _⟩
      have hD : active D.ctx d := ⟨hd,(HM.ctx d hd).mpr hM⟩
      obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.context j d) ⟨hR.1,hD⟩
      exact ⟨v,M.one,j,d,hv,hTag1,hR.1.1,hd,Or.inr (Or.inl ⟨rfl,⟨hR.1,hD⟩,hT⟩),
        Or.inr (Or.inl ⟨rfl,Or.inl ⟨hdb,rfl,rfl,rfl⟩⟩)⟩
  · have hI := (HM.inn r hR.1).mp hR.2
    have hD : active D.inn d := ⟨hd,(HM.inn d hd).mpr (hroute.2.2 hI)⟩
    obtain ⟨v,hv,hT⟩ := target_exists F HV S D k (.inside d) hD
    exact ⟨v,nv M 2,M.zero,d,hv,le_refl F _,F.B9 _,hd,Or.inr (Or.inr ⟨rfl,rfl,hD,hT⟩),Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)⟩

theorem new_edge_exists (R : RUN M) (D : Masks M N) (k a b lo hi lo' hi' t tag j r d f : M.Num) (Q : M.Str)
    (ha : strict M a N) (hb : strict M b N) (hne : a≠b)
    (hA : Span M (capM M q n N) P a lo hi) (hB : Span M (capM M q n N) P b lo' hi')
    (hn : M.le lo lo'∧M.le hi' hi) (HM : MasksExact M (capM M q n N) N P D lo hi lo' hi')
    (HQ : OriginExact D k Q) (hO : M.bit (originIdx M t tag j r) Q)
    (hd : strict M d N) (hf : f=nv M 4∨f=nv M 5)
    (hBranch : pbit M P r 6 M.one) (hF : M.bit (idxM M r f d) P) :
    ∃ v,strict M v (copySize M D.out.total D.ctx.total D.inn.total k) ∧ NewEdge M N k a b P Q t f v := by
  obtain ⟨ht,htag,hj,hr,hOrig⟩ := (HQ _ _ _ _).mp hO
  obtain ⟨hrd,hP⟩ := old_child_parent F HV S HC r d f hr hd hf hBranch hF
  have hd0 : d≠M.zero := fun he=>by subst d; exact hrd.2 (F.B7 _ _ hrd.1 (F.B9 _))
  obtain ⟨v,tag',j',r',hv,htag',hj',hr',hOrig',hRoute⟩ :=
    route_destination F HV S HC R D k a b lo hi lo' hi' t tag j r d ha hb hne hA hB hn HM hOrig hd hd0 hP
  exact ⟨v,hv,tag,htag,j,hj,r,hr.1,tag',htag',j',hj',r',hr'.1,d,hd.1,hO,
    (HQ _ _ _ _).mpr ⟨hv,htag',hj',hr',hOrig'⟩,hd,hBranch,hF,hRoute⟩

#print axioms old_child_parent
#print axioms outer_context
#print axioms route_destination
#print axioms new_edge_exists
end ATG.PaperIPumpingEdgeExist1076
