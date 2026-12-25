import PaperIPumpingCopyLinkInverse1076
import PaperIPumpingBoundary1076

namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingCopyOrigin1075 ATG.PaperIPumpingParent1075 ATG.PaperIPumpingPartition1075
open ATG.PaperIPumpingBoundary1076
noncomputable section
set_option maxHeartbeats 2000000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem old_child_parent {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (r d f:M.Num)(hr:strict M r h)(hd:strict M d h)(hf:f=nv M 4∨f=nv M 5)
    (hB:pbit M P r 6 M.one)(hD:M.bit (idxM M r f d) P):
    Parent M (capM M q n h) P d r:=by
  have hcap:=span_bounds M HV ss q n h
  have hOne:M.le M.one (capM M q n h):=
    le_trans A HV ss _ _ _ (one_le_positive A HV ss _ HC.1) hcap.1
  have hdC:M.le d (capM M q n h):=le_trans A HV ss _ _ _ hd.1 hcap.2.2
  have hrd:=old_child_strict A HV ss HC r d f hr hd hf hB hD
  have hd0:d≠M.zero:=by
    intro he;subst d;exact hrd.2 (A.B7 _ _ hrd.1 (A.B9 _))
  refine Or.inr ⟨hd0,?_⟩
  rcases leaf_or_fork A HV ss HC hr with hL|⟨i,z,l,s,m,hFork,hRL,hRS,hNe,hLS,hRS',hLP,hRP⟩
  · exact False.elim ((one_positive A HV ss).2
      (field_unique' A HV ss HC hr 6 (by decide) hL ⟨hOne,hB⟩))
  · rcases hf with rfl|rfl
    · have he:=field_unique' A HV ss HC hr 4 (by decide) ⟨hdC,hD⟩ hFork.2.2.1
      exact he.symm ▸ hLP
    · have he:=field_unique' A HV ss HC hr 5 (by decide) ⟨hdC,hD⟩ hFork.2.2.2.1
      exact he.symm ▸ hRP

/-- These two mask soundness implications are precisely the needed parts
of the actual interval partition, not assumptions about parent uniqueness. -/
theorem parent_descriptor_actual {h q n:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b lo hi lo' hi':M.Num)
    (ha:strict M a h)(hb:strict M b h)
    (hA:Span M (capM M q n h) P a lo hi)(hB:Span M (capM M q n h) P b lo' hi')
    (hCtx:∀ r,active D.ctx r→Inside M (capM M q n h) P lo hi r)
    (hInn:∀ r,active D.inn r→Inside M (capM M q n h) P lo' hi' r)
    (t tag j r d:M.Num)(hO:Origin M D k t tag j r)
    (hd:strict M d h)(hd0:d≠M.zero)(hp:Parent M (capM M q n h) P d r):
    ParentDescriptor M a b tag j d:=by
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  rcases hO with ⟨rfl,rfl,hr,_⟩|⟨rfl,⟨hj,hr⟩,_⟩|⟨rfl,rfl,hr,_⟩
  · exact ⟨fun _=>rfl,fun h=>False.elim (h01 h),fun h=>False.elim (h02 h)⟩
  · refine ⟨fun h=>False.elim (h.elim (fun h=>h01 h.symm) h12),?_,fun h=>False.elim (h12 h)⟩
    intro _ he
    subst d
    exact parent_span_outside_self A HV ss HC a r lo hi ha hd0 hA hp (hCtx r hr)
  · refine ⟨fun _=>rfl,fun h=>False.elim (h12 h.symm),?_⟩
    intro _ he
    subst d
    exact parent_span_outside_self A HV ss HC b r lo' hi' hb hd0 hB hp (hInn r hr)

theorem origin_target_unique {h:M.Num}(D:Masks M h)(k t v tag j r:M.Num)
    (hU:Origin M D k t tag j r)(hV:Origin M D k v tag j r):t=v:=by
  obtain ⟨x,hx,hTx,hEx⟩:=(origin_iff_slot A HV ss D k t tag j r).mp hU
  obtain ⟨y,hy,hTy,hEy⟩:=(origin_iff_slot A HV ss D k v tag j r).mp hV
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  have exy:x=y:=by
    cases x <;>cases y <;>simp only [encodes] at hEx hEy <;>grind
  subst y
  exact target_unique A HV ss D k x hx t v hTx hTy

theorem new_edge_parent_unique {h q n:M.Num}{P F T B Q:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b lo hi lo' hi':M.Num)
    (ha:strict M a h)(hb:strict M b h)
    (hA:Span M (capM M q n h) P a lo hi)(hB:Span M (capM M q n h) P b lo' hi')
    (hCtx:∀ r,active D.ctx r→Inside M (capM M q n h) P lo hi r)
    (hInn:∀ r,active D.inn r→Inside M (capM M q n h) P lo' hi' r)
    (t w f g v:M.Num)(hQ:OriginExact D k Q)
    (hf:f=nv M 4∨f=nv M 5)(hg:g=nv M 4∨g=nv M 5)
    (hE:NewEdge M h k a b P Q t f v)(hE':NewEdge M h k a b P Q w g v):t=w:=by
  obtain ⟨tag,htag,j,hj,r,hr,tag',htag',j',hj',r',hr',d,hd,hO,hO',hd',hF,hD,hRoute⟩:=hE
  obtain ⟨tg,htg,i,hii,s,hs,tg',htg',i',hii',s',hs',e,he,hS,hS',he',hG,hE',hRoute'⟩:=hE'
  obtain ⟨_,_,_,hr0,hX⟩:=(hQ _ _ _ _).mp hO
  obtain ⟨_,_,_,hs0,hY⟩:=(hQ _ _ _ _).mp hS
  obtain ⟨_,_,_,_,hU⟩:=(hQ _ _ _ _).mp hO'
  obtain ⟨_,_,_,_,hV⟩:=(hQ _ _ _ _).mp hS'
  obtain ⟨ht,hCopyEq,hSrcEq⟩:=origin_unique A HV ss D k _ _ _ _ _ _ _ hU hV
  subst tg';subst i';subst s'
  have hPar:=old_child_parent A HV ss HC r d f hr0 hd' hf hF hD
  have hPar':=old_child_parent A HV ss HC s e g hs0 he' hg hG hE'
  have hrd:=old_child_strict A HV ss HC r d f hr0 hd' hf hF hD
  have hse:=old_child_strict A HV ss HC s e g hs0 he' hg hG hE'
  have hd0:d≠M.zero:=by intro hh;subst d;exact hrd.2 (A.B7 _ _ hrd.1 (A.B9 _))
  have he0:e≠M.zero:=by intro hh;subst e;exact hse.2 (A.B7 _ _ hse.1 (A.B9 _))
  have hP1:=parent_descriptor_actual A HV ss HC D k a b lo hi lo' hi' ha hb hA hB hCtx hInn t tag j r d hX hd' hd0 hPar
  have hP2:=parent_descriptor_actual A HV ss HC D k a b lo hi lo' hi' ha hb hA hB hCtx hInn w tg i s e hY he' he0 hPar'
  obtain ⟨ht,hi,he⟩:=inverse_routed_unique A HV ss k a b tag j d tg i e tag' j' r' hP1 hP2 hRoute hRoute'
  subst tg;subst i;subst e
  have hrEq:=parent_unique A HV ss HC d r s hd' hPar hPar'
  subst s
  exact origin_target_unique A HV ss D k t w tag j r hX hY

#print axioms old_child_parent
#print axioms parent_descriptor_actual
#print axioms origin_target_unique
#print axioms new_edge_parent_unique
end
end ATG.PaperIPumpingCopyLinks1076
