import TokenStep3409
import Rewind3409
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def tokenValue(a b c:Nat):Nat:=4*(a-1)+2*(b-1)+(c-1)
def twoState(a b:Nat):Nat:=2*(2+(a-1))+(b-1)

-- Entire original three-bit token, including actual completed rewind
-- after any nonstroke. Result time is exact, not an asymptotic bound.
include P in
theorem wholeToken(ρ:A.Env)(q b n T i e W F ip run mx:A.α)(a0 a1 a2:Nat)
    (ctx:WidthCtx A P ρ q b n T e W F)(hr:leP A run mx)
    (hT0:ltP A i T)(hT1:ltP A (sc M i) T)(hT2:ltP A (sc M (sc M i)) T)
    (hI0:ltP A ip (sc M n))(hI1:ltP A (sc M ip) (sc M n))(hI2:ltP A (sc M (sc M ip)) (sc M n))
    (hRTime:ltP A (A.add (sc M (sc M (sc M i))) run) T)
    (ha0:1≤a0)(ha0':a0≤2)(ha1:1≤a1)(ha1':a1≤2)(ha2:1≤a2)(ha2':a2≤2)
    (h0:inputSymbolI M n ip (num M a0) F)(h1:inputSymbolI M n (sc M ip) (num M a1) F)
    (h2:inputSymbolI M n (sc M (sc M ip)) (num M a2) F)
    (hf:WidthFrame A P q b n T i (num M 1) ip (A.succ run) mx W):
    let i3:=sc M (sc M (sc M i))
    let ip3:=sc M (sc M (sc M ip))
    if tokenValue a0 a1 a2=4 then
      WidthFrame A P q b n T i3 (num M 1) ip3 (A.succ (A.succ run)) (maxStep A run mx) W
    else WidthFrame A P q b n T (A.succ (A.add i3 run)) (num M 1) ip3 (A.succ A.zero) mx W:=by
  have f1:=canonicalPrefix A P ρ q b n T i e W F ip (A.succ run) mx 1 a0 ctx hT0 hI0 (by decide) (by decide) ha0 ha0' h0 hf
  have f2:=canonicalPrefix A P ρ q b n T (sc M i) e W F (sc M ip) (A.succ run) mx (2+(a0-1)) a1 ctx hT1 hI1 (by omega) (by omega) ha1 ha1' h1 f1
  change WidthFrame A P q b n T (sc M (sc M i)) (num M (twoState a0 a1)) (sc M (sc M ip)) (A.succ run) mx W at f2
  have hI3:leP A (sc M (sc M (sc M ip))) (sc M n):=by
    rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hI2
  by_cases hs:tokenValue a0 a1 a2=4
  · have he:twoState a0 a1=6 ∧ a2=1:=by unfold tokenValue at hs;unfold twoState;omega
    rw [he.1] at f2
    have he2:a2=1:=he.2
    subst a2
    simp only [if_pos hs]
    exact canonicalThirdStroke A P ρ q b n T (sc M (sc M i)) e W F (sc M (sc M ip)) run mx ctx hT2 hI2 hr h2 f2
  · have hl:4≤twoState a0 a1:=by unfold twoState;omega
    have hu:twoState a0 a1<8:=by unfold twoState;omega
    have hNot:2*(twoState a0 a1-4)+(a2-1)≠4:=by unfold twoState tokenValue at *;omega
    have f3:=canonicalThirdOther A P ρ q b n T (sc M (sc M i)) e W F (sc M (sc M ip)) run mx (twoState a0 a1) a2
      ctx hT2 hI2 hl hu ha2 ha2' hNot h2 f2
    simp only [if_neg hs]
    exact rewindExit A P ρ run q b n T (sc M (sc M (sc M i))) e W F (sc M (sc M (sc M ip))) mx ctx hI3 hr hRTime f3

#print axioms wholeToken
end ATG.PAResearch.A3409
