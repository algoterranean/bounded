import BranchStep3013
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957 ATG.PaperII.NativeStateSix2949
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Literal actual branch fields, with new state and head selectable.
def FinishFields3013(n T h i p0 p1 s W:A.α):Prop:=
  (M).bit (stateAtI M q b n T i (num M 6)) W∧
  (M).bit (stateAtI M q b n T (sc M i) s) W∧
  (M).bit (inputAtI M q b n T i h) W∧
  (M).bit (inputAtI M q b n T (sc M i) h) W∧
  (M).bit (headAtI M q b n T i A.zero p0) W∧
  (M).bit (headAtI M q b n T (sc M i) A.zero p1) W∧
  (∀j,ltP A A.zero j→ltP A j (num M 5)→
     (M).bit (headAtI M q b n T i j A.zero) W∧
     (M).bit (headAtI M q b n T (sc M i) j A.zero) W)∧
  (∀j p,ltP A A.zero j→ltP A j (num M 5)→leP A p T→
    pairAtI M W (cellAtI M q b n T i j p) A.zero∧
    pairAtI M W (cellAtI M q b n T (sc M i) j p) A.zero)

-- False digit finishes increment: actual state2, input unchanged,
-- write1 trit 2 and head left. New assignment is literal succ x.
include P in
theorem falseFullStep3013(n T x h i k W F:A.α)(hk:ltP A k n)
    (hh:leP A h (A.succ n))(hp:leP A (A.succ k) T)
    (hpre:lowerOnes2941 A P x k)(hz:¬(M).bit k x)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (hfields:FinishFields3013 A P n T h i (A.succ k) k (num M 2) W)
    (ht0:linkedTape2957 A P q b n T i x k W)
    (ht1:linkedTape2957 A P q b n T (sc M i) (A.succ x) A.zero W):
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  obtain ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks⟩:=hfields
  have hp1:leP A k T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  apply branchFullStep3013 A P n T h i (A.succ k) k W F 1 (by decide) hh hp hp1 hrank hs0 hs1 hi0 hi1 hw0 hw1 hheads hblanks
  · rw [show num M 1=oneA A from zero_add A C _]
    exact falseRead3013 A P q b n T x i k W hk hp hz ht0
  · exact Or.inl ⟨rfl,Or.inr (scEq3005 A P k).symm⟩
  · exact falseWrite3013 A P q b n T x i k W hk hpre hz ht0 ht1

-- Overflow scans blank after assignment, actual state67 NO, held
-- input/work heads, blank remains unchanged. No artificial sentinel.
include P in
theorem overflowFullStep3013(n T x h i W F:A.α)
    (hh:leP A h (A.succ n))(hp:leP A (A.succ n) T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (hfields:FinishFields3013 A P n T h i (A.succ n) (A.succ n) (num M 67) W)
    (ht0:linkedTape2957 A P q b n T i x n W)
    (ht1:linkedTape2957 A P q b n T (sc M i) x n W):
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  obtain ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks⟩:=hfields
  apply branchFullStep3013 A P n T h i (A.succ n) (A.succ n) W F 0 (by decide) hh hp hp hrank hs0 hs1 hi0 hi1 hw0 hw1 hheads hblanks
  · exact blankReadOverflow3013 A P q b n T x i W hp ht0
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · exact overflowWrite3013 A P q b n T x i W ht0 ht1

#print axioms falseFullStep3013
#print axioms overflowFullStep3013
end ATG.PAResearch.L2781
