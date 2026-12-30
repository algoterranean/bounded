import StrokeGrid3069
import FrameShape3021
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

-- Every selected literal-parser phase with actual bounded controls
-- and head elapsed bound obeys historical dynShape. The same assignment
-- provides all work trits, not only the single scanned cell.
include P in
theorem strokeShape3069(n T x h0 p0 start j r W F:A.α)(m k:Nat)(hm:m<8)(hk:k<3)(hr:r=num M k)
    (hn:leP A n T)
    (hh:leP A (A.add h0 (strokeIndex3069 A P j r)) (A.succ n))
    (hp:leP A (A.add p0 j) T)
    (hrow:leP A (A.add p0 j) (A.add start (strokeIndex3069 A P j r)))
    (hf:RowFrame3021 A P q b n T x W (A.add start (strokeIndex3069 A P j r))
      (A.add h0 (strokeIndex3069 A P j r)) (num M ([base m,first m 1,second m 2].getD k 0)) (A.add p0 j) A.zero):
    Eval M (stepEnvI M q b n T (A.add start (strokeIndex3069 A P j r)) A.zero)
      (stringsI M codeW W F) (dynShape .decision (free 4) 0):=by
  have hstate:([base m,first m 1,second m 2].getD k 0)≤67:=by
    have hk':k=0∨k=1∨k=2:=by omega
    rcases hk' with rfl|rfl|rfl <;> simp [base,first,second] <;> omega
  have hs:leP A (num M ([base m,first m 1,second m 2].getD k 0)) (A.succ q):=by
    rw [←numSucc2973 A P 66]
    exact numMono2965 A P _ _ hstate
  apply (shapeExact2997 M q b n T _ codeW W F (C).add0 (add_assoc A C)).mpr
  exact frameShape3021 A P q b n T x W _ _ _ _ _ hs hh hrow hp hn hf

#print axioms strokeShape3069
end ATG.PAResearch.L2781
