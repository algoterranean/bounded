import PaperIPumpingLeafCover1076
import PaperIPumpingAncestorStrict1076
import PaperIPumpingCardinal1076
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula ATGPaperIIIModEntail
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingLeafCover1076 ATG.PaperIPumpingAncestorStrict1076
open ATG.PaperIPumpingPartition1075 PaperI.DenseRank1075
open ATG.GuardedResourcePrograms ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 2500000

def leafMaskFormula : Formula :=
  .and insideFormula ((fieldF (free 1) (free 0) 6 zero 0) 0)

theorem leaf_mask_sem (M:Model)(C lo hi r:M.Num)(P:M.Str):
    Eval M (push r (insideEnv M C lo hi)) (fun _=>P) leafMaskFormula↔
      Inside M C P lo hi r∧Leaf M C P r:=by
  change (_ ∧ _) ↔ _
  rw [inside_sem M r C lo hi P]
  rfl

def leafRankFormula : Formula :=
  let u:=free 0;let v:=free 1;let N:=free 2;let C:=free 3;let lo:=free 4
  (existsN N fun r=>
    and (lt r N) (and (atRow N u r 0) (fieldF C r 1 (add lo v) 1))) 0

theorem leaf_rank_sem (M:Model)(N C lo u v:M.Num)(U P:M.Str):
    Eval M (rectEnv u v (push N (push C (fun _=>lo)))) (pairEnv U P) leafRankFormula↔
      ∃ r,strict M r N∧row M N u r U∧Field M C P r 1 (M.add lo v):=by
  simp only [leafRankFormula,existsN,PaperI.NativeFormula.and,lt,atRow,addr,fieldF,Field,pbit,idxM,
    free,le,bit,add,mul,pairE,pairT_model,numeral,evalNatTerm_generic,nv,Eval,evalTerm,push,rectEnv,pairEnv,
    if_true,if_false,Nat.one_ne_zero,row,strict]
  constructor
  · rintro ⟨r,_,hr,hU,hF⟩;exact ⟨r,hr,hU,hF⟩
  · rintro ⟨r,hr,hU,hF⟩;exact ⟨r,hr.1,hr,hU,hF⟩

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss
variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

omit HC in
theorem subtree_leaf_mask (C lo hi N:M.Num)(P:M.Str):
    ∃ X:M.Str,M.le (M.length X) N∧∀ r,strict M r N→
      (M.bit r X↔Inside M C P lo hi r∧Leaf M C P r):=by
  obtain ⟨X,hX,hB⟩:=comprehension_of_satisfies M HV leafMaskFormula (insideEnv M C lo hi) (fun _=>P) N
  exact ⟨X,hX,fun r hr=>(hB r hr).trans (leaf_mask_sem M C lo hi r P)⟩

theorem subtree_leaf_count (R:RUN M)(PH:PHP M) {r lo hi d a:M.Num}{X C:M.Str}
    (hr:strict M r N)(hS:Span M (capM M q n N) P r lo hi)(hd:M.add lo d=hi)
    (hX:∀ t,strict M t N→(M.bit t X↔Inside M (capM M q n N) P lo hi t∧Leaf M (capM M q n N) P t))
    (HCX:CountRows M N X C)(ha:CountAt M N N a C):a=d:=by
  let Cap:=capM M q n N
  obtain ⟨U,_,hU,hUE⟩:=inverse_rank_table F HV ss HCX ha
  obtain ⟨Z,_,hZ⟩:=rect_emit F HV ss a d (push N (push Cap (fun _=>lo))) (pairEnv U P) leafRankFormula
  have hRel (u v:M.Num)(hu:strict M u a)(hv:strict M v d):
      row M d u v Z↔∃ t,strict M t N∧M.bit t X∧CountAt M N t u C∧
        Field M Cap P t 1 (M.add lo v):=by
    rw [hZ _ _ hu hv,leaf_rank_sem]
    constructor
    · rintro ⟨t,ht,hT,hField⟩
      exact ⟨t,ht,(hUE _ _ hu ht).mp hT |>.1,(hUE _ _ hu ht).mp hT |>.2,hField⟩
    · rintro ⟨t,ht,htX,htC,hField⟩
      exact ⟨t,ht,(hUE _ _ hu ht).mpr ⟨htX,htC⟩,hField⟩
  have hUnique (t t' u:M.Num)(ht:strict M t N)(ht':strict M t' N)(hTX:M.bit t X)
      (hTX':M.bit t' X)(hF:Field M Cap P t 1 u)(hF':Field M Cap P t' 1 u):t=t':=by
    obtain ⟨⟨i,k,hs,_,_⟩,hL⟩:=(hX t ht).mp hTX
    obtain ⟨⟨i',k',hs',_,_⟩,hL'⟩:=(hX t' ht').mp hTX'
    have heI:=field_unique' F HV ss HC ht 1 (by decide) hF hs.1
    have heI':=field_unique' F HV ss HC ht' 1 (by decide) hF' hs'.1
    subst i;subst i'
    have heK:=leaf_span_unit F HV ss HC ht hL hs
    have heK':=leaf_span_unit F HV ss HC ht' hL' hs'
    subst k;subst k'
    exact span_eq_node F HV ss HC R t t' u (suc M u) ht ht' hs hs'
  have hB:RectBijection M a d Z:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro u hu
      obtain ⟨t,ht,hT,_⟩:=hU u hu
      obtain ⟨htX,htC⟩:=(hUE _ _ hu ht).mp hT
      obtain ⟨⟨i,k,hs,hlo,hhi⟩,hLeaf⟩:=(hX t ht).mp htX
      obtain ⟨v,hv⟩:=(le_difference F HV ss _ _).mp hlo
      have hik:=(span_valid F HV ss HC ht hs).1
      have hid:strict M i hi:=strict_le_trans F HV ss _ _ _ hik hhi
      have hvd:strict M v d:=by
        rw [←hv,←hd] at hid
        exact ⟨le_cancel_add_left F HV ss _ _ _ hid.1,fun e=>hid.2 (congrArg (M.add lo) e)⟩
      refine ⟨v,hvd,(hRel _ _ hu hvd).mpr ⟨t,ht,htX,htC,hv.symm ▸ hs.1⟩,?_⟩
      intro v' hv' hV'
      obtain ⟨t',ht',htX',htC',hF'⟩:=(hRel _ _ hu hv').mp hV'
      have he:=active_rank_injective F HV ss HCX ht'.1 ht.1 htX' htX htC' htC rfl
      subst t'
      have heI:=field_unique' F HV ss HC ht 1 (by decide) hF' hs.1
      exact add_cancel_left F HV ss _ _ _ (heI.trans hv.symm)
    · intro u u' v hu hu' hv hR hR'
      obtain ⟨t,ht,hTX,hTC,hF⟩:=(hRel _ _ hu hv).mp hR
      obtain ⟨t',ht',hTX',hTC',hF'⟩:=(hRel _ _ hu' hv).mp hR'
      have he:=hUnique t t' _ ht ht' hTX hTX' hF hF'
      subst t'
      exact count_unique F HV ss HCX ht.1 hTC hTC'
    · intro v hv
      have hix:M.le lo (M.add lo v):=F.B8 _ _
      have hxh:strict M (M.add lo v) hi:=by rw [←hd];exact add_strict_left F HV ss _ _ _ hv
      obtain ⟨t,ht,hL,hST,hLo,hHi⟩:=subtree_leaf_cover F HV ss HC hr hS ⟨hix,hxh⟩
      have htX: M.bit t X:=(hX t ht).mpr ⟨⟨_,_,hST,hLo,hHi⟩,hL⟩
      obtain ⟨u,hu⟩:=count_exists F HV ss HCX ht.1
      have hua:=active_rank_lt F HV ss HCX (le_refl F _) ht htX hu ha
      exact ⟨u,hua,(hRel _ _ hua hv).mpr ⟨t,ht,htX,hu,hST.1⟩⟩
  exact bijection_eq F HV ss PH hB

#print axioms leaf_mask_sem
#print axioms leaf_rank_sem
#print axioms subtree_leaf_mask
#print axioms subtree_leaf_count
end
end ATG.PaperIPumpingCardinal1076
