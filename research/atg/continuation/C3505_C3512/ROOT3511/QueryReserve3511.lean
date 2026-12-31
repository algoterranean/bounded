import CallPolynomial3511
import SourceWindow3495
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.L3321 ATG.PAResearch.L2573 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3495 ATG.PAResearch.ROOT3503
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P
noncomputable def callExponent3511(d:A.α):A.α:=
 let e:=A.add (A.mul (num M 7) d) (num M 9)
 A.add (num M 11) (A.add e e)

-- Genuine source firstRecord *and* one uniform polynomial reserve for
-- the entire call-budget expression. The physical target transition
-- provider must still be supplied separately.
include P in
theorem sourceAndReserve3511(e d U N n mx:A.α)
 (hm:leP A mx n)(hsolve:∀z,¬NumericBad A P e d z)
 (hU:@RawHead3331 M U N)
 (hQ:leP A (A.mul (nv M 3) N) (queryCap3479 A P n mx mx)):
 ∃q b rawlen t W,∃ans:Bool,
   Eval M (stepEnvI M q b rawlen t A.zero A.zero) (stringsI M e W U) (firstRecord ans)∧
   rawlen=A.mul (nv M 3) N∧
   leP A t (pw (A.add n (num M 2)) (A.mul (num M 7) d))∧
   leP A (callReserve3511 A P t rawlen) (pw (A.add n (num M 2)) (callExponent3511 A P d))∧
   (if ans then NumericSat A P U else ¬NumericSat A P U):=by
 obtain ⟨q,b,k,t,W,ans,hrec,hk,hkQ,ht,hans⟩:=sourceWindow3495 A P e d U N (queryCap3479 A P n mx mx) hsolve hU hQ
 have hbase:=queryPolynomial3503 A P n mx hm
 have hbase':leP A (A.add (queryCap3479 A P n mx mx) (twoA A)) (pw (A.add n (num M 2)) (num M 7)):=by
   rw [show twoA A=num M 2 from by rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _];rfl]
   exact hbase
 have hp:=powerBaseMono3321 A P _ _ d hbase'
 rw [←powerCompose3321 A P (num M 7) d (A.add n (num M 2))] at hp
 have ht':=le_trans A C _ _ _ ht hp
 have hk':leP A k (pw (A.add n (num M 2)) (num M 7)):=
   le_trans A C _ _ _ hkQ (le_trans A C _ _ _ (add_ge_left A _ _) hbase)
 exact ⟨q,b,k,t,W,ans,hrec,hk,ht',callPolynomial3511 A P n d t k ht' hk',hans⟩

#print axioms sourceAndReserve3511
end ATG.PAResearch.ROOT3511
