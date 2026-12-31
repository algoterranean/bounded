import ClearChild3451
import FirstCall3449
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3435
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3449
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual original compiled wrapper reaches the source decision core.
-- Its physical query readback is exactly the historical negative unit
-- child of F; the first decision call itself is not yet simulated here.
include P in
theorem actualFirstCallChild3451(ρ:A.Env)(q b n T start e W F mx N cap:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)
    (hEnd:leP A (firstCallTime A P start n) T)
    (hpay:leP A (A.add (appendBase3447 A mx n) (num M 15)) T)
    (hn:n=A.mul (nv M 3) N)
    (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (num M 2) (appendBase3447 A mx n) mx n F (num M 1) (num M 1) A.zero W):
    ∃B V,FirstBits A P B∧
      ClearFrame A P q b n T (firstCallTime A P start n) (num M 67) (A.succ n) (A.succ mx) mx n F (num M 1) (num M 15) B A.zero W∧
      QuerySlice3443 A P q b n T (firstCallTime A P start n) mx (A.add n (num M 15)) W V∧
      @RawHead3331 M V (A.add N (nv M 5))∧
      (∀a,GlobalRawVerifier M V a (A.add N (nv M 5))↔
        GlobalRawVerifier M F a N∧¬(M).bit A.zero a)∧
      (∀U,QuerySlice3443 A P q b n T (firstCallTime A P start n) mx (A.add n (num M 15)) W U→U=V):=by
  obtain ⟨B,_,_,hb,hclear⟩:=actualFirstCall A P ρ q b n T start e W F mx ctx hmx hEnd hf
  obtain ⟨V,hv,hhead,hval,huniq⟩:=clearFirstChildVal3451 A P q b n T (firstCallTime A P start n) (num M 67)
    (A.succ n) (A.succ mx) mx N F (num M 1) B A.zero W cap hn hF hg hcap hmx hpay hb hclear
  exact ⟨B,V,hb,hclear,hv,hhead,hval,huniq⟩

#print axioms actualFirstCallChild3451
end ATG.PAResearch.Z3451
