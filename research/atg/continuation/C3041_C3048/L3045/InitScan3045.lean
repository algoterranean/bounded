import InitTape3045
import TokenData3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

theorem initScanMeta3045(a:Nat)(ha:a=1∨a=2):
    liveDest3029 1 a 0=1∧liveActions3029 1 a 0=[1,0,0,0,0,2,2,1,1,1,1]:=by
  rcases ha with rfl|rfl <;> exact ⟨rfl,rfl⟩

-- Actual state1 initialization on one input data bit: both heads move
-- right, real blank cell becomes false, every other cell unchanged.
include P in
theorem initScanStep3045(n T row j W F:A.α)(hj:ltP A j n)
    (hp:leP A (A.succ (A.succ j)) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (hs0:(M).bit (stateAtI M q b n T row (num M 1)) W)
    (hs1:(M).bit (stateAtI M q b n T (sc M row) (num M 1)) W)
    (hi0:(M).bit (inputAtI M q b n T row (A.succ j)) W)
    (hi1:(M).bit (inputAtI M q b n T (sc M row) (A.succ (A.succ j))) W)
    (h0:(M).bit (headAtI M q b n T row A.zero (A.succ j)) W)
    (h1:(M).bit (headAtI M q b n T (sc M row) A.zero (A.succ (A.succ j))) W)
    (hheads:∀l,ltP A A.zero l→ltP A l (num M 5)→
      (M).bit (headAtI M q b n T row l A.zero) W∧
      (M).bit (headAtI M q b n T (sc M row) l A.zero) W)
    (hblanks:∀l p,ltP A A.zero l→ltP A l (num M 5)→leP A p T→
      pairAtI M W (cellAtI M q b n T row l p) A.zero∧
      pairAtI M W (cellAtI M q b n T (sc M row) l p) A.zero)
    (ht0:InitialTape3045 A P n T row j W)
    (ht1:InitialTape3045 A P n T (sc M row) (A.succ j) W):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  have hex:∃d:Nat,d<2∧dataBit3037 A P F j d:=by
    by_cases h:(M).bit j F
    · exact ⟨1,by decide,Or.inr ⟨rfl,h⟩⟩
    · exact ⟨0,by decide,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨d,hd,hbit⟩:=hex
  have ha:d+1=1∨d+1=2:=by omega
  obtain ⟨dst,acts⟩:=initScanMeta3045 (d+1) ha
  have hpn:leP A (A.succ j) n:=(succ_le_lt A C _ _).mpr hj
  have hnext:leP A (A.succ (A.succ j)) (A.succ n):=by
    obtain ⟨u,hu⟩:=hpn;exact ⟨u,by rw [succ_add A C,hu]⟩
  have hh:leP A (A.succ j) (A.succ n):=le_trans A C _ _ _ hpn (lt_le A _ _ (lt_self_succ A C _))
  have hp0:leP A (A.succ j) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  refine liveFullStep3029 A P n T (A.succ j) (A.succ (A.succ j)) row (A.succ j) (A.succ (A.succ j)) W F
    1 (d+1) 0 (by decide) (by omega) (by decide) hh hnext (dataSymbol3037 A P F n j d hj hbit)
    hp0 hp hrank hs0 ?_ hi0 hi1 h0 h1 hheads hblanks (initReadBlank3045 A P n T row j W hp0 ht0) ?_ ?_ ?_
  · rw [dst];exact hs1
  · rw [acts];exact dataRight3037 A P n j hj
  · rw [acts];exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
  · rw [acts,show num M ([1,0,0,0,0,2,2,1,1,1,1].getD 0 0)=oneA A from zero_add A C _]
    exact initWrite3045 A P n T row j W ht0 ht1

#print axioms initScanMeta3045
#print axioms initScanStep3045
end ATG.PAResearch.L2781
