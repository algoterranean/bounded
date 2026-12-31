import FirstChild3451
import ClearTape3455
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual scratch-cleared and rewound frame (in particular states 23
-- and 67). Earlier original formula remains the physical input; decoded
-- query is the actual appended child, not a fresh abstract formula.
include P in
theorem clearFirstChildVal3451(q b n T row s ip h mx N F r B out W cap:A.α)
    (hn:n=A.mul (nv M 3) N)
    (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hr:leP A r mx)(hpay:leP A (A.add (appendBase3447 A mx n) (num M 15)) T)
    (hb:∀i:Nat,i<15→((M).bit (num M i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14))
    (hf:ClearFrame A P q b n T row s ip h mx n F r (num M 15) B out W):
    ∃V,QuerySlice3443 A P q b n T row mx (A.add n (num M 15)) W V∧
      @RawHead3331 M V (A.add N (nv M 5))∧
      (∀a,GlobalRawVerifier M V a (A.add N (nv M 5))↔
           GlobalRawVerifier M F a N∧¬(M).bit A.zero a)∧
      (∀U,QuerySlice3443 A P q b n T row mx (A.add n (num M 15)) W U→U=V):=by
  obtain ⟨_,hOld,hNew,_,_,_,_⟩:=clearFullTape3455 A P q b n T row s ip h mx n F r (num M 15) B out W hr hpay hf
  exact firstChildValFromTape3451 A P q b n T row mx N F B W cap hn hF hg hcap hb hOld hNew

#print axioms clearFirstChildVal3451
end ATG.PAResearch.Z3451
