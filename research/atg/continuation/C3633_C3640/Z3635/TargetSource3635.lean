import MacroGeometry3635
import SourceOutFrame3627
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1300000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem targetSourceFrame3635(q b n U i N ip J S c x:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (hSrc:SFrame A P q b n U i N ip J H V):
 SFrame A P q b n U i N ip J (targetHeads3635 A P H S N c) (spentClockV3579 A P V x):=by
 refine ⟨hSrc.1,hSrc.2.1,?_⟩
 intro j hj
 obtain ⟨k,hk,hj'⟩:=finiteIndex2973 A P j 2 (lt_le A _ _ hj)
 have hlt:k<2:=by
   by_contra h
   have he:k=2:=by omega
   subst k;rw [hj'] at hj;exact lt_irrefl A C _ hj
 subst j
 rw [targetHeadsLow3635 A P H S N c k (by omega)]
 obtain ⟨hH,hBit,hCells⟩:=hSrc.2.2 (num M k) hj
 exact ⟨hH,hBit,fun p hp=>by rw [spentLow3635 A P V x p k (by omega)];exact hCells p hp⟩

include P in
theorem targetSourceOut3635(q b n U i old J x:A.α)(V:A.α→A.α→A.α)
 (hOut:SourceOutMap3627 A P q b n U i old J V):
 SourceOutMap3627 A P q b n U i old J (spentClockV3579 A P V x):=by
 obtain ⟨hLen,hl,hMark,hPre,hTail⟩:=hOut
 exact ⟨hLen,hl,(spentLow3635 A P V x A.zero 2 (by decide)).trans hMark,
  fun j hj=>(spentLow3635 A P V x _ 2 (by decide)).trans (hPre j hj),
  fun j hj=>(spentLow3635 A P V x _ 2 (by decide)).trans (hTail j hj)⟩

include P in
theorem targetSourceState3635(V:A.α→A.α→A.α)(x consumed N:A.α)
 (hSep:V (num M 4) (A.succ (A.add x consumed))=num M 2)
 (hUnary:∀h,ltP A (A.succ (A.add x consumed)) h→leP A h (A.add (A.succ (A.add x consumed)) N)→V (num M 4) h=num M 1)
 (hTail:∀h,ltP A (A.add (A.succ (A.add x consumed)) N) h→V (num M 4) h=A.zero):
 let S:=A.succ (A.add x consumed)
 let VV:=spentClockV3579 A P V x
 VV (num M 4) S=num M 2∧
 (∀h,ltP A S h→leP A h (A.add S N)→VV (num M 4) h=num M 1)∧
 ∀h,ltP A (A.add S N) h→VV (num M 4) h=A.zero:=by
 dsimp only
 have hlt:ltP A x (A.succ (A.add x consumed)):=le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _)
 refine ⟨(spentAbove3635 A P V x _ hlt).trans hSep,?_,?_⟩
 · intro h hh hle
   exact (spentAbove3635 A P V x h (lt_trans A C _ _ _ hlt hh)).trans (hUnary h hh hle)
 · intro h hh
   exact (spentAbove3635 A P V x h (lt_trans A C _ _ _ hlt (le_lt_trans A C _ _ _ (add_ge_left A _ _) hh))).trans (hTail h hh)
#print axioms targetSourceFrame3635
#print axioms targetSourceOut3635
#print axioms targetSourceState3635
end ATG.PAResearch.Z3635
