import PieceGrid3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Actual terminal freeze in old dynStep, for either YES or NO.
include P in
theorem freezeFrame3029(n T x h row head cursor W F:A.α)(s:Nat)
    (hs:66≤s)(hs':s≤67)(hh:ltP A h (A.add n (num M 2)))(hp:leP A head T)
    (f0:RowFrame3021 A P q b n T x W row h (num M s) head cursor)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M s) head cursor):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  apply (dynStepExact M q b n T row codeW W F).mpr
  have hq:leP A (num M s) (sc M q):=by
    rw [show sc M q=num M 67 from rfl];exact numMono2965 A P _ _ hs'
  have hq':ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ hs')
  have hbit:=(frameOneHot3021 A P q b n T x W h (num M s) row head cursor hq' hh hp f0).1 _ hq'
  refine ⟨num M s,hq,hbit.mpr rfl,?_,?_⟩
  · intro hlt
    have hle:leP A q (num M s):=numMono2965 A P _ _ hs
    have he:leP A (num M s) q:=hlt.1
    have hn1:s≤66:=(numLe2981 A P _ _).mp he
    have hn:s=66:=by omega
    exact False.elim (hlt.2 (congrArg (num M) hn))
  · intro _ j _ hj
    have hlt:ltP A j (width2965 A P q n T):=((le_lt_or_eq A C _ _).mp hj.1).resolve_right hj.2
    change (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row j) W↔
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (sc M row) j) W
    exact (f0 j hlt).trans (f1 j hlt).symm

#print axioms freezeFrame3029
end ATG.PAResearch.L2781
