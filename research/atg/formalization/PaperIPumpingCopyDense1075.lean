import PaperIPumpingCopyRank1075
import PaperIPumpingDenseRank1075

/-! Genuine dense enumeration of copied parse slots from three
represented mask/count tables. The numerical target address is the
outside block, k replicated context blocks, and inside block.
This establishes valid slot↔target row bijection; local parse row
construction and final node-count equation are separate. -/
namespace ATG.PaperIPumpingCopyDense1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open PaperI.RelDFA PaperI.DenseRank1075 PaperIPumpingCopyRank1075
set_option maxHeartbeats 1500000

structure Mask (M:Model)(h:M.Num) where
  X : M.Str
  C : M.Str
  total : M.Num
  count : CountRows M h X C
  last : CountAt M h h total C

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

def active {h:M.Num}(m:Mask M h)(r:M.Num):Prop :=
  strict M r h ∧ M.bit r m.X

def rank {h:M.Num}(m:Mask M h)(r u:M.Num):Prop :=
  CountAt M h r u m.C

theorem mask_rank {h:M.Num}(m:Mask M h)(r:M.Num)(hr:active m r):
    ∃ u,strict M u m.total ∧ rank m r u := by
  obtain ⟨u,hu⟩:=count_exists A HV ss m.count hr.1.1
  exact ⟨u,active_rank_lt A HV ss m.count (le_refl A _) hr.1 hr.2 hu m.last,hu⟩

theorem mask_inverse {h:M.Num}(m:Mask M h)(u:M.Num)(hu:strict M u m.total):
    ∃ r,active m r ∧ rank m r u := by
  obtain ⟨r,hr,hb,hc⟩:=rank_surjective A HV ss m.count (le_refl A _) m.last hu
  exact ⟨r,⟨hr,hb⟩,hc⟩

theorem mask_rank_unique {h:M.Num}(m:Mask M h)(r u v:M.Num)
    (hr:active m r)(hu:rank m r u)(hv:rank m r v):u=v :=
  count_unique A HV ss m.count hr.1.1 hu hv

theorem mask_rank_injective {h:M.Num}(m:Mask M h)(r s u:M.Num)
    (hr:active m r)(hs:active m s)(hu:rank m r u)(hv:rank m s u):r=s :=
  active_rank_injective A HV ss m.count hr.1.1 hs.1.1 hr.2 hs.2 hu hv rfl

structure Masks (M:Model)(h:M.Num) where
  out : Mask M h
  ctx : Mask M h
  inn : Mask M h

def nodeLegal {h:M.Num}(D:Masks M h)(k:M.Num):Slot M→Prop
  | .outside r=>active D.out r
  | .context j r=>strict M j k ∧ active D.ctx r
  | .inside r=>active D.inn r

def ranked {h:M.Num}(D:Masks M h):Slot M→Slot M→Prop
  | .outside r,.outside u=>rank D.out r u
  | .context j r,.context t u=>j=t ∧ rank D.ctx r u
  | .inside r,.inside u=>rank D.inn r u
  | _,_=>False

def rankLegal {h:M.Num}(D:Masks M h)(k:M.Num):Slot M→Prop :=
  legal M D.out.total D.ctx.total D.inn.total k

theorem ranked_exists {h:M.Num}(D:Masks M h)(k:M.Num)(v:Slot M)(hv:nodeLegal D k v):
    ∃ r,rankLegal D k r ∧ ranked D v r := by
  cases v with
  | outside i=>
    obtain ⟨u,hu,hr⟩:=mask_rank A HV ss D.out i hv
    exact ⟨.outside u,hu,hr⟩
  | context j i=>
    obtain ⟨u,hu,hr⟩:=mask_rank A HV ss D.ctx i hv.2
    exact ⟨.context j u,⟨hv.1,hu⟩,rfl,hr⟩
  | inside i=>
    obtain ⟨u,hu,hr⟩:=mask_rank A HV ss D.inn i hv
    exact ⟨.inside u,hu,hr⟩

theorem ranked_inverse {h:M.Num}(D:Masks M h)(k:M.Num)(r:Slot M)(hr:rankLegal D k r):
    ∃ v,nodeLegal D k v ∧ ranked D v r := by
  cases r with
  | outside u=>
    obtain ⟨i,hi,hr⟩:=mask_inverse A HV ss D.out u hr
    exact ⟨.outside i,hi,hr⟩
  | context j u=>
    obtain ⟨i,hi,hri⟩:=mask_inverse A HV ss D.ctx u hr.2
    exact ⟨.context j i,⟨hr.1,hi⟩,rfl,hri⟩
  | inside u=>
    obtain ⟨i,hi,hr⟩:=mask_inverse A HV ss D.inn u hr
    exact ⟨.inside i,hi,hr⟩

theorem ranked_unique {h:M.Num}(D:Masks M h)(k:M.Num)(v r s:Slot M)
    (hv:nodeLegal D k v)(hr:ranked D v r)(hs:ranked D v s):r=s := by
  cases v <;> cases r <;> cases s <;> simp only [ranked] at hr hs
  all_goals try contradiction
  · exact congrArg Slot.outside (mask_rank_unique A HV ss D.out _ _ _ hv hr hs)
  · obtain ⟨he,hr⟩:=hr
    obtain ⟨he',hs⟩:=hs
    subst_vars
    rw [mask_rank_unique A HV ss D.ctx _ _ _ hv.2 hr hs]
  · exact congrArg Slot.inside (mask_rank_unique A HV ss D.inn _ _ _ hv hr hs)

theorem ranked_injective {h:M.Num}(D:Masks M h)(k:M.Num)(v w r:Slot M)
    (hv:nodeLegal D k v)(hw:nodeLegal D k w)(hr:ranked D v r)(hs:ranked D w r):v=w := by
  cases r <;> cases v <;> cases w <;> simp only [ranked] at hr hs
  all_goals try contradiction
  · exact congrArg Slot.outside (mask_rank_injective A HV ss D.out _ _ _ hv hw hr hs)
  · obtain ⟨he,hr⟩:=hr
    obtain ⟨he',hs⟩:=hs
    subst_vars
    rw [mask_rank_injective A HV ss D.ctx _ _ _ hv.2 hw.2 hr hs]
  · exact congrArg Slot.inside (mask_rank_injective A HV ss D.inn _ _ _ hv hw hr hs)

def target {h:M.Num}(D:Masks M h)(k:M.Num)(v:Slot M)(n:M.Num):Prop :=
  ∃ r,rankLegal D k r ∧ ranked D v r ∧ address M D.out.total D.ctx.total k r=n

theorem target_exists {h:M.Num}(D:Masks M h)(k:M.Num)(v:Slot M)(hv:nodeLegal D k v):
    ∃ n,strict M n (copySize M D.out.total D.ctx.total D.inn.total k)∧target D k v n := by
  obtain ⟨r,hr,hv'⟩:=ranked_exists A HV ss D k v hv
  exact ⟨_,address_range A HV ss _ _ _ _ _ hr,r,hr,hv',rfl⟩

theorem target_unique {h:M.Num}(D:Masks M h)(k:M.Num)(v:Slot M)(hv:nodeLegal D k v)
    (a b:M.Num)(ha:target D k v a)(hb:target D k v b):a=b := by
  obtain ⟨r,hr,hr',he⟩:=ha
  obtain ⟨s,hs,hs',hf⟩:=hb
  have e:=ranked_unique A HV ss D k v r s hv hr' hs'
  subst s
  exact he.symm.trans hf

theorem target_inverse {h:M.Num}(D:Masks M h)(k n:M.Num)
    (hn:strict M n (copySize M D.out.total D.ctx.total D.inn.total k)):
    ∃ v,nodeLegal D k v ∧ target D k v n := by
  obtain ⟨r,hr,he⟩:=address_surjective A HV ss D.out.total D.ctx.total D.inn.total k n hn
  obtain ⟨v,hv,hvr⟩:=ranked_inverse A HV ss D k r hr
  exact ⟨v,hv,r,hr,hvr,he⟩

theorem target_injective {h:M.Num}(D:Masks M h)(k n:M.Num)(v w:Slot M)
    (hv:nodeLegal D k v)(hw:nodeLegal D k w)(hV:target D k v n)(hW:target D k w n):v=w := by
  obtain ⟨r,hr,hr',he⟩:=hV
  obtain ⟨s,hs,hs',hf⟩:=hW
  have e:=address_injective A HV ss _ _ _ _ r s hr hs (he.trans hf.symm)
  subst s
  exact ranked_injective A HV ss D k v w r hv hw hr' hs'

#print axioms mask_rank
#print axioms mask_inverse
#print axioms mask_rank_unique
#print axioms mask_rank_injective
#print axioms ranked_exists
#print axioms ranked_inverse
#print axioms ranked_unique
#print axioms ranked_injective
#print axioms target_exists
#print axioms target_unique
#print axioms target_inverse
#print axioms target_injective
end ATG.PaperIPumpingCopyDense1075
