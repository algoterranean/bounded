import PaperIPumpingCopyLinkTable1076
import PaperIPumpingLargerStep1075

namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingCopyOrigin1075 ATG.PaperIPumpingCopyOrder1076
noncomputable section
set_option maxHeartbeats 1800000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem tags_distinct : M.zero≠M.one∧M.zero≠nv M 2∧M.one≠nv M 2:=by
  have h1:=nv_one A HV ss
  rw [←h1]
  exact ⟨nv_ne A 0 1 (by decide),nv_ne A 0 2 (by decide),nv_ne A 1 2 (by decide)⟩

theorem routed_unique (k a b tag j d tg1 j1 r1 tg2 j2 r2:M.Num)
    (h1:Routed M k a b tag j d tg1 j1 r1)
    (h2:Routed M k a b tag j d tg2 j2 r2):tg1=tg2∧j1=j2∧r1=r2:=by
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  unfold Routed at h1 h2
  unfold strict at h1 h2
  grind

theorem routed_before (k a b tag j r d tag' j' r':M.Num)(v w:Slot M)
    (hV:encodes M tag j r v)(hW:encodes M tag' j' r' w)
    (hR:Routed M k a b tag j d tag' j' r')(hOld:strict M r d):Before M v w:=by
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  cases v <;>cases w <;>simp only [encodes] at hV hW
  all_goals
    obtain ⟨h1,h2,h3⟩:=hV
    obtain ⟨h4,h5,h6⟩:=hW
    subst_vars
    simp only [Before]
  all_goals
    unfold Routed at hR
    have hj (i:M.Num):strict M i (suc M i):=(A.B11 _ _).mp (le_refl A _)
    grind

theorem old_child_strict {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (r d f:M.Num)(hr:strict M r h)(hd:strict M d h)(hf:f=nv M 4∨f=nv M 5)
    (hB:pbit M P r 6 M.one)(hD:M.bit (idxM M r f d) P):strict M r d:=by
  have hcap:=span_bounds M HV ss q n h
  have hOne:M.le M.one (capM M q n h):=
    le_trans A HV ss _ _ _ (one_le_positive A HV ss _ HC.1) hcap.1
  have hdC:M.le d (capM M q n h):=le_trans A HV ss _ _ _ hd.1 hcap.2.2
  rcases leaf_or_fork A HV ss HC hr with hL|⟨i,e,l,s,m,hFork,hRL,hRS,_⟩
  · exact False.elim ((one_positive A HV ss).2
      (field_unique' A HV ss HC hr 6 (by decide) hL ⟨hOne,hB⟩))
  · rcases hf with rfl|rfl
    · have he:=field_unique' A HV ss HC hr 4 (by decide) ⟨hdC,hD⟩ hFork.2.2.1
      exact he.symm ▸ hRL
    · have he:=field_unique' A HV ss HC hr 5 (by decide) ⟨hdC,hD⟩ hFork.2.2.2.1
      exact he.symm ▸ hRS

def OriginExact {h:M.Num}(D:Masks M h)(k:M.Num)(Q:M.Str):Prop:=
  ∀ t tag j r,M.bit (originIdx M t tag j r) Q↔
      strict M t (copySize M D.out.total D.ctx.total D.inn.total k)∧
      M.le tag (nv M 2)∧M.le j k∧strict M r h∧Origin M D k t tag j r

theorem new_edge_order {h q n:M.Num}{P F T B Q:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b t f v:M.Num)(hQ:OriginExact D k Q)
    (hf:f=nv M 4∨f=nv M 5)(hE:NewEdge M h k a b P Q t f v):strict M t v:=by
  obtain ⟨tag,htag,j,hj,r,hr,tag',htag',j',hj',r',hr',d,hd,hO,hO',hd',hB,hF,hRoute⟩:=hE
  obtain ⟨ht,_,_,hr0,hX⟩:=(hQ _ _ _ _).mp hO
  obtain ⟨hv,_,_,hr'0,hY⟩:=(hQ _ _ _ _).mp hO'
  obtain ⟨x,hx,hTx,hEx⟩:=(origin_iff_slot A HV ss D k t tag j r).mp hX
  obtain ⟨y,hy,hTy,hEy⟩:=(origin_iff_slot A HV ss D k v tag' j' r').mp hY
  have hOld:=old_child_strict A HV ss HC r d f hr0 hd' hf hB hF
  exact target_order A HV ss D k x y t v hx hy hTx hTy
    (routed_before A HV ss k a b tag j r d tag' j' r' x y hEx hEy hRoute hOld)

/-- Same parent and original field cannot produce two different new children. -/
theorem new_edge_unique {h q n:M.Num}{P F T B Q:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b t f v w:M.Num)(hQ:OriginExact D k Q)
    (hf:f=nv M 4∨f=nv M 5)(hE:NewEdge M h k a b P Q t f v)
    (hE':NewEdge M h k a b P Q t f w):v=w:=by
  obtain ⟨tag,htag,j,hj,r,hr,tag',htag',j',hj',r',hr',d,hd,hO,hO',hd',hB,hF,hRoute⟩:=hE
  obtain ⟨tg,htg,i,hi,s,hs,tg',htg',i',hi',s',hs',e,he,hS,hS',he',hB',hF',hRoute'⟩:=hE'
  obtain ⟨_,_,_,hr0,hX⟩:=(hQ _ _ _ _).mp hO
  obtain ⟨_,_,_,hs0,hY⟩:=(hQ _ _ _ _).mp hS
  obtain ⟨et,ei,er⟩:=origin_unique A HV ss D k _ _ _ _ _ _ _ hX hY
  subst tg;subst i;subst s
  have hcap: M.le h (capM M q n h):=(span_bounds M HV ss q n h).2.2
  have hdC:=le_trans A HV ss _ _ _ hd hcap
  have heC:=le_trans A HV ss _ _ _ he hcap
  have heq:d=e:=by
    rcases hf with rfl|rfl
    · exact field_unique' A HV ss HC hr0 4 (by decide) ⟨hdC,hF⟩ ⟨heC,hF'⟩
    · exact field_unique' A HV ss HC hr0 5 (by decide) ⟨hdC,hF⟩ ⟨heC,hF'⟩
  subst e
  obtain ⟨ht,hi,hs⟩:=routed_unique A HV ss k a b tag j d tag' j' r' tg' i' s' hRoute hRoute'
  subst tg';subst i';subst s'
  obtain ⟨_,_,_,_,hU⟩:=(hQ _ _ _ _).mp hO'
  obtain ⟨_,_,_,_,hV⟩:=(hQ _ _ _ _).mp hS'
  obtain ⟨x,hx,hTx,hEx⟩:=(origin_iff_slot A HV ss D k v tag' j' r').mp hU
  obtain ⟨y,hy,hTy,hEy⟩:=(origin_iff_slot A HV ss D k w tag' j' r').mp hV
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  have exy:x=y:=by
    cases x <;>cases y <;>simp only [encodes] at hEx hEy <;>grind
  subst y
  exact target_unique A HV ss D k x hx v w hTx hTy

#print axioms tags_distinct
#print axioms routed_unique
#print axioms routed_before
#print axioms old_child_strict
#print axioms new_edge_order
#print axioms new_edge_unique
end
end ATG.PaperIPumpingCopyLinks1076
