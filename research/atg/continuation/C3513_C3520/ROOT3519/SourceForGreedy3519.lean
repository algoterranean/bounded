import QueryReserve3511
import CompiledPostReceipt3503
import AppendRead3451
namespace ATG.PAResearch.ROOT3519
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.L3321 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3511
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3483
open ATG.PAResearch.ROOT3503 ATG.PAResearch.ROOT3495 ATG.PAResearch.A3497 ATG.PAResearch.D3452
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

noncomputable def other3519(n mx degree:A.α):A.α:=
 A.add (pw (A.add n (num M 2)) (callExponent3511 A P degree)) (flipCap3479 A P n mx)

-- For the *actual already-produced* negative unit query, obtain a genuine
-- firstRecord for exactly the same original source static header, raw
-- child length, and common physical call+flip payment.
include P in
theorem sourceForGreedy3519(q b E0 R0 degree n mx N U r B U0:A.α)
 (hsrc:Static3229 A P q b E0 R0)
 (hsolve:∀z,¬NumericBad A P E0 degree z)
 (hmx:leP A mx n)(hr:ltP A r mx)
 (hK:leP A (A.mul (nv M 3) N) (queryCap3479 A P n mx r))
 (hcat:MarkedConcat3443 A P (A.mul (nv M 3) N) (unitLength3459 A P r) U B U0):
 let raw:=A.add (A.mul (nv M 3) N) (unitLength3459 A P r)
 ∃t Z,∃ans:Bool,
   Eval M (stepEnvI M q b raw t A.zero A.zero) (stringsI M E0 Z U0) (firstRecord ans)∧
   leP A (A.add (callReserve3511 A P t raw) (flipElapsed3479 A P (A.mul (nv M 3) N) (A.succ r)))
     (other3519 A P n mx degree)∧
   (if ans then NumericSat A P U0 else ¬NumericSat A P U0):=by
 let raw:=A.add (A.mul (nv M 3) N) (unitLength3459 A P r)
 let N':=A.add N (unitTokens3459 A P r)
 have hhead:@RawHead3331 M U0 N':=concatenatedHead3451 A P U B U0 N (unitTokens3459 A P r) hcat
 have hraw:raw=A.mul (nv M 3) N':=unitRawLengthAdd3483 A P N r
 have hK':leP A (A.mul (nv M 3) N') (queryCap3479 A P n mx mx):=by
   rw [←hraw]
   exact queryCapUniform3479 A P raw n mx (A.succ r) ((succ_le_lt A C _ _).mpr hr)
     (queryCapStep3479 A P _ _ _ _ hK hr)
 obtain ⟨q',b',k,t,Z,ans,hrec,hk,ht,hreserve,hans⟩:=sourceAndReserve3511 A P E0 degree U0 N' n mx hmx hsolve hhead hK'
 have hg:=prefixFromTrace3269 A P q' b' k t E0 Z U0 ((firstRecordExact3229 A P q' b' k t E0 Z U0 ans).mp hrec).1
 obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' E0 R0 Z hsrc hg.static
 subst q';subst b'
 have hk':k=raw:=hk.trans hraw.symm
 subst k
 rw [←hraw] at hrec hreserve
 exact ⟨t,Z,ans,hrec,addMono3479 A P _ _ _ _ hreserve
   (flipCapBound3479 A P _ n mx r hr hK),hans⟩

-- Payment of both the selected source call and possible positive flip.
include P in
theorem callReserveFits3519(call T t raw K r other:A.α)
 (hPay:leP A (A.add call other) T)
 (hCost:leP A (A.add (callReserve3511 A P t raw) (flipElapsed3479 A P K (A.succ r))) other):
 leP A (A.add call (callReserve3511 A P t raw)) T:=by
 exact le_trans A C _ _ _
   (add_mono_left A C _ _ _ (le_trans A C _ _ _ (add_ge_left A _ _) hCost)) hPay

#print axioms sourceForGreedy3519
#print axioms callReserveFits3519
end ATG.PAResearch.ROOT3519
