import PaperIPumpingCopyLinkOrder1076

namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingCopyOrigin1075
noncomputable section
set_option maxHeartbeats 1800000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem routed_injective (k a b tag j d e tag' j' r':M.Num)
    (h1:Routed M k a b tag j d tag' j' r')
    (h2:Routed M k a b tag j e tag' j' r'):d=e:=by
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  have hj:=neq_suc_self A j
  unfold Routed at h1 h2
  unfold strict at h1 h2
  grind

theorem old_children_distinct {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (r d e:M.Num)(hr:strict M r h)(hd:strict M d h)(he:strict M e h)
    (hB:pbit M P r 6 M.one)(hD:pbit M P r 4 d)(hE:pbit M P r 5 e):d≠e:=by
  have hcap:=span_bounds M HV ss q n h
  have hOne:M.le M.one (capM M q n h):=
    le_trans A HV ss _ _ _ (one_le_positive A HV ss _ HC.1) hcap.1
  have hdC:M.le d (capM M q n h):=le_trans A HV ss _ _ _ hd.1 hcap.2.2
  have heC:M.le e (capM M q n h):=le_trans A HV ss _ _ _ he.1 hcap.2.2
  rcases leaf_or_fork A HV ss HC hr with hL|⟨i,z,l,s,m,hFork,hRL,hRS,hNe,_⟩
  · exact False.elim ((one_positive A HV ss).2
      (field_unique' A HV ss HC hr 6 (by decide) hL ⟨hOne,hB⟩))
  · have hde:=field_unique' A HV ss HC hr 4 (by decide) ⟨hdC,hD⟩ hFork.2.2.1
    have hee:=field_unique' A HV ss HC hr 5 (by decide) ⟨heC,hE⟩ hFork.2.2.2.1
    exact fun heq=>hNe (hde.symm.trans (heq.trans hee))

theorem new_children_distinct {h q n:M.Num}{P F T B Q:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b t v w:M.Num)(hQ:OriginExact D k Q)
    (hE:NewEdge M h k a b P Q t (nv M 4) v)
    (hE':NewEdge M h k a b P Q t (nv M 5) w):v≠w:=by
  intro he
  subst w
  obtain ⟨tag,htag,j,hj,r,hr,tag',htag',j',hj',r',hr',d,hd,hO,hO',hd',hB,hF,hRoute⟩:=hE
  obtain ⟨tg,htg,i,hi,s,hs,tg',htg',i',hi',s',hs',e,he,hS,hS',he',hB',hF',hRoute'⟩:=hE'
  obtain ⟨_,_,_,hr0,hX⟩:=(hQ _ _ _ _).mp hO
  obtain ⟨_,_,_,hs0,hY⟩:=(hQ _ _ _ _).mp hS
  obtain ⟨et,ei,er⟩:=origin_unique A HV ss D k _ _ _ _ _ _ _ hX hY
  subst tg;subst i;subst s
  obtain ⟨_,_,_,_,hU⟩:=(hQ _ _ _ _).mp hO'
  obtain ⟨_,_,_,_,hV⟩:=(hQ _ _ _ _).mp hS'
  obtain ⟨ht,hi,hs⟩:=origin_unique A HV ss D k _ _ _ _ _ _ _ hU hV
  subst tg';subst i';subst s'
  exact old_children_distinct A HV ss HC r d e hr0 hd' he' hB hF hF'
    (routed_injective A HV ss k a b tag j d e tag' j' r' hRoute hRoute')

theorem leaf_no_edge {h q n:M.Num}{P F T B Q:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b t f v:M.Num)(hQ:OriginExact D k Q)
    (hL:NewLeaf M h k P Q t)(hE:NewEdge M h k a b P Q t f v):False:=by
  obtain ⟨tg,htg,i,hi,s,hs,hS,hS0⟩:=hL
  obtain ⟨tag,htag,j,hj,r,hr,tag',htag',j',hj',r',hr',d,hd,hO,hO',hd',hB,hF,hRoute⟩:=hE
  obtain ⟨_,_,_,hr0,hX⟩:=(hQ _ _ _ _).mp hO
  obtain ⟨_,_,_,hs0,hY⟩:=(hQ _ _ _ _).mp hS
  obtain ⟨et,ei,er⟩:=origin_unique A HV ss D k _ _ _ _ _ _ _ hX hY
  subst s
  have hOne:M.le M.one (capM M q n h):=le_trans A HV ss _ _ _
    (one_le_positive A HV ss _ HC.1) (span_bounds M HV ss q n h).1
  exact (one_positive A HV ss).2
    (field_unique' A HV ss HC hr0 6 (by decide) ⟨A.B9 _,hS0⟩ ⟨hOne,hB⟩)

#print axioms routed_injective
#print axioms old_children_distinct
#print axioms new_children_distinct
#print axioms leaf_no_edge
end
end ATG.PaperIPumpingCopyLinks1076
