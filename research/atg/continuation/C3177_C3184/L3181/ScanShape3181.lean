import InitScanFields3053
import FrameLive3181
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7

include P in
theorem scanShapeLive3181(n T j0 W h s row head:A.α)
    (hs:ltP A s q)(hh:leP A h (A.succ n))
    (hhead:leP A head row)(hk:leP A head T)(hn:leP A n T)(hjT:leP A j0 T)
    (hW:ScanFrame3053 A P n T row j0 h s head W):
    shapeI2997 M q b n T row W∧LiveRow3181 A P n T row W:=by
  have hs0:leP A s (A.succ q):=lt_le A _ _ (lt_trans A C _ _ _ hs (lt_self_succ A C _))
  have hnum(z:A.α):A.add z (num M 2)=A.succ (A.succ z):=by
    rw [show num M 2=A.succ (A.succ A.zero) by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl]
    change A.add z (A.succ (A.succ A.zero))=_
    rw [(C).addS,(C).addS,(C).add0]
  have hstate:ltP A s (qSize2973 A P q):=by
    rw [qSize2973,hnum]
    exact (lt_succ_le A C _ _).mpr hs0
  have hin:ltP A h (A.add n (num M 2)):=by
    rw [hnum]
    exact (lt_succ_le A C _ _).mpr hh
  obtain ⟨hst,hinp,hhd⟩:=scanFrameOneHot3053 A P n T W h s row head j0 hstate hin hk hW
  have hsc(z:A.α):sc M z=A.succ z:=add_one A C z
  have hstate' (a:A.α)(ha:leP A a (sc M q)):ltP A a (qSize2973 A P q):=by
    rw [hsc] at ha
    rw [qSize2973,hnum]
    exact (lt_succ_le A C _ _).mpr ha
  have hin' (a:A.α)(ha:leP A a (sc M n)):ltP A a (A.add n (num M 2)):=by
    rw [hsc] at ha
    rw [hnum]
    exact (lt_succ_le A C _ _).mpr ha
  have hlive:LiveRow3181 A P n T row W:=by
    have hq:ltP A q (qSize2973 A P q):=by rw [qSize2973,hnum];exact lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _)
    have hq':ltP A (sc M q) (qSize2973 A P q):=by rw [qSize2973,hnum,hsc];exact lt_self_succ A C _
    exact ⟨fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ ((hst _ hq).mp he ▸ hs),fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ ((hst _ hq').mp he ▸ lt_trans A C _ _ _ hs (by rw [hsc];exact lt_self_succ A C _))⟩
  refine ⟨?_,hlive⟩
  refine ⟨⟨s,(hsc q).symm ▸ hs0,fun j hj=>hst j (hstate' j hj)⟩,⟨h,(hsc n).symm ▸ hh,fun j hj=>hinp j (hin' j hj)⟩,?_⟩
  intro j _ hj
  have hj' : ltP A j (num M 5):=((le_lt_or_eq A C _ _).mp hj.1).resolve_right hj.2
  clear hj
  have hj:=hj'
  rcases zero_or_succ A C j with rfl|⟨l,rfl⟩
  · refine ⟨⟨head,hhead,hk,?_⟩,?_⟩
    · intro r hr
      rw [hhd _ _ hj hr]
      exact ⟨fun ha=>ha.elim And.right (fun h=>False.elim (lt_irrefl A C _ h.1)),fun he=>Or.inl ⟨rfl,he⟩⟩
    · intro p hp
      obtain ⟨hl,hh⟩:=scanFrameTape3053 A P n T row j0 h s head W hW p hp
      by_cases he:(M).bit (sc M (cellAtI M q b n T row A.zero p)) W
      · refine ⟨num M 1,numMono2965 A P 1 2 (by decide),Or.inr (Or.inl ⟨zero_add A C _,hl,he⟩)⟩
      · exact ⟨A.zero,zero_le A C _,Or.inl ⟨rfl,hl,he⟩⟩
  · have hj0:=succ_pos A C l
    refine ⟨⟨A.zero,zero_le A C _,zero_le A C _,?_⟩,fun p hp=>⟨A.zero,zero_le A C _,scanFrameBlank3053 A P n T row j0 h s head W _ p hjT hj0 hj hp hW⟩⟩
    intro r hr
    rw [hhd _ _ hj hr]
    exact ⟨fun ha=>ha.elim (fun h=>False.elim ((C).noZero l h.1)) And.right,fun he=>Or.inr ⟨hj0,he⟩⟩

#print axioms scanShapeLive3181
end ATG.PAResearch.L2781
