import PaperIPumpingRepeatBlocks1075
import PaperIIICNBare

/-! Actual dense target-address arithmetic for a pumping parse
copy: outside block, k consecutive copies of the context block,
then the inner subtree block. Zero-length blocks and k=0 are allowed.
Only ordinary represented number operations are used. Source masks
and their actual count rows are separate from this address lemma. -/
namespace ATG.PaperIPumpingCopyRank1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel
open ATG.PaperIPumpingRepeatBlocks1075
set_option maxHeartbeats 1500000

inductive Slot (M:Model)
  | outside : M.Num→Slot M
  | context : M.Num→M.Num→Slot M
  | inside : M.Num→Slot M

def copySize (M:Model)(o c i k:M.Num):M.Num :=
  M.add (M.add o (M.mul k c)) i

def middleEnd (M:Model)(o c k:M.Num):M.Num := M.add o (M.mul k c)

def legal (M:Model)(o c i k:M.Num):Slot M→Prop
  | .outside u=>strict M u o
  | .context j u=>strict M j k ∧ strict M u c
  | .inside u=>strict M u i

def address (M:Model)(o c k:M.Num):Slot M→M.Num
  | .outside u=>u
  | .context j u=>M.add (M.add o (M.mul j c)) u
  | .inside u=>M.add (middleEnd M o c k) u

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem middle_bounds (o c k j u:M.Num)(hj:strict M j k)(hu:strict M u c):
    M.le o (address M o c k (.context j u)) ∧
    strict M (address M o c k (.context j u)) (middleEnd M o c k) := by
  let b:Block M:=⟨o,M.zero,c,k⟩
  have h:At M b (address M o c k (.context j u)) (M.add M.zero u):=
    ⟨j,hj,u,hu,rfl,rfl⟩
  exact ⟨at_lower A HV ss _ _ _ h,at_upper A HV ss _ _ _ h⟩

theorem inside_bounds (o c i k u:M.Num)(hu:strict M u i):
    M.le (middleEnd M o c k) (address M o c k (.inside u)) ∧
    strict M (address M o c k (.inside u)) (copySize M o c i k) := by
  exact ⟨A.B8 _ _,add_strict_left A HV ss u i _ hu⟩

theorem address_range (o c i k:M.Num)(v:Slot M)(hv:legal M o c i k v):
    strict M (address M o c k v) (copySize M o c i k) := by
  cases v with
  | outside u=>
    exact strict_le_trans A HV ss _ _ _ hv
      (le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _))
  | context j u=>exact strict_le_trans A HV ss _ _ _ (middle_bounds A HV ss _ _ _ _ _ hv.1 hv.2).2 (A.B8 _ _)
  | inside u=>exact (inside_bounds A HV ss _ _ _ _ _ hv).2

theorem address_injective (o c i k:M.Num)(v w:Slot M)
    (hv:legal M o c i k v)(hw:legal M o c i k w)
    (he:address M o c k v=address M o c k w):v=w := by
  cases v with
  | outside u=>
    cases w with
    | outside u'=>exact congrArg Slot.outside he
    | context j u'=>
      change u=address M o c k (.context j u') at he
      exact False.elim (hv.2 (A.B7 _ _ hv.1 (he.symm ▸ (middle_bounds A HV ss _ _ _ _ _ hw.1 hw.2).1)))
    | inside u'=>
      change u=address M o c k (.inside u') at he
      exact False.elim (hv.2 (A.B7 _ _ hv.1 (he.symm ▸ le_trans A HV ss _ _ _ (A.B8 _ _)
        (inside_bounds A HV ss _ _ _ _ _ hw).1)))
  | context j u=>
    cases w with
    | outside u'=>
      change address M o c k (.context j u)=u' at he
      exact False.elim (hw.2 (A.B7 _ _ hw.1 (he ▸ (middle_bounds A HV ss _ _ _ _ _ hv.1 hv.2).1)))
    | context j' u'=>
      change M.add (M.add o (M.mul j c)) u=M.add (M.add o (M.mul j' c)) u' at he
      rw [add_assoc A HV ss,add_assoc A HV ss] at he
      have hsum:=add_cancel_left A HV ss _ _ _ he
      obtain ⟨rfl,rfl⟩:=rect_unique_general A HV ss j j' u u' c hv.2 hw.2 hsum
      rfl
    | inside u'=>
      have hh:=(middle_bounds A HV ss o c k j u hv.1 hv.2).2
      exact False.elim (hh.2 (A.B7 _ _ hh.1 (he.symm ▸ (inside_bounds A HV ss _ _ _ _ _ hw).1)))
  | inside u=>
    cases w with
    | outside u'=>
      change address M o c k (.inside u)=u' at he
      exact False.elim (hw.2 (A.B7 _ _ hw.1 (he ▸ le_trans A HV ss _ _ _ (A.B8 _ _)
        (inside_bounds A HV ss _ _ _ _ _ hv).1)))
    | context j' u'=>
      have hh:=(middle_bounds A HV ss o c k j' u' hw.1 hw.2).2
      exact False.elim (hh.2 (A.B7 _ _ hh.1 (he ▸ (inside_bounds A HV ss _ _ _ _ _ hv).1)))
    | inside u'=>
      exact congrArg Slot.inside (add_cancel_left A HV ss _ _ _ he)

theorem address_surjective (o c i k r:M.Num)(hr:strict M r (copySize M o c i k)):
    ∃ v,legal M o c i k v ∧ address M o c k v=r := by
  by_cases hO:strict M r o
  · exact ⟨.outside r,hO,rfl⟩
  have hOr:M.le o r := by
    rcases A.B10 o r with h|h
    · exact h
    · by_cases e:o=r
      · exact e ▸ le_refl A _
      · exact False.elim (hO ⟨h,Ne.symm e⟩)
  by_cases hM:strict M r (middleEnd M o c k)
  · obtain ⟨d,hd⟩:=(le_difference A HV ss o r).mp hOr
    have hD:strict M d (M.mul k c) := by
      have hh:=hM
      rw [←hd,middleEnd] at hh
      exact strict_cancel_add_left A HV ss _ _ _ hh
    have hc:strict M M.zero c := by
      refine ⟨A.B9 _,?_⟩
      intro he
      rw [←he,A.B5] at hD
      exact hD.2 (A.B7 _ _ hD.1 (A.B9 _))
    obtain ⟨j,_,u,_,hEq,hU⟩:=divmod_total A HV ss d c hc
    have hJ:strict M j k := by
      rcases A.B10 j k with h|h
      · refine ⟨h,?_⟩
        intro e
        have hd' : M.le (M.mul k c) d := by
          rw [hEq,←e,mul_comm A HV ss];exact A.B8 _ _
        exact hD.2 (A.B7 _ _ hD.1 hd')
      · have hmul:=mul_mono A HV ss k j c h
        have hd' : M.le (M.mul j c) d := by rw [hEq,mul_comm A HV ss];exact A.B8 _ _
        exact False.elim (hD.2 (A.B7 _ _ hD.1 (le_trans A HV ss _ _ _ hmul hd')))
    refine ⟨.context j u,⟨hJ,hU⟩,?_⟩
    change M.add (M.add o (M.mul j c)) u=r
    rw [add_assoc A HV ss,mul_comm A HV ss j c,←hEq,hd]
  · have hMle:M.le (middleEnd M o c k) r := by
      rcases A.B10 (middleEnd M o c k) r with h|h
      · exact h
      · by_cases e:middleEnd M o c k=r
        · exact e ▸ le_refl A _
        · exact False.elim (hM ⟨h,Ne.symm e⟩)
    obtain ⟨u,hu⟩:=(le_difference A HV ss _ _).mp hMle
    have hU:strict M u i := by
      have hh:=hr
      rw [←hu,copySize] at hh
      exact strict_cancel_add_left A HV ss _ _ _ hh
    exact ⟨.inside u,hU,hu⟩

#print axioms middle_bounds
#print axioms inside_bounds
#print axioms address_range
#print axioms address_injective
#print axioms address_surjective
end ATG.PaperIPumpingCopyRank1075
