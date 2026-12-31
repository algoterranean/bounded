import SourceWindow3495
import MonotoneBudget3479
namespace ATG.PAResearch.ROOT3503
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.L3321 ATG.PAResearch.L2573
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3495
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

include P in
theorem powerTwoFour3503:pw (num M 2) (num M 4)=num M 16:=by
 have step (k:Nat):pw (num M 2) (num M (k+1))=A.mul (num M 2) (pw (num M 2) (num M k)):=by
   rw [numSucc2973 A P k,power_succ]
 rw [step 3,step 2,step 1,step 0,show num M 0=A.zero from rfl,power_zero,
     show oneA A=num M 1 from (zero_add A C _).symm,
     ←numMul2981 A P 2 1,←numMul2981 A P 2 2,←numMul2981 A P 2 4,←numMul2981 A P 2 8]

include P in
theorem unitPolynomial3503(n mx:A.α)(hm:leP A mx n):
 let b:=A.add n (num M 2)
 leP A (unitCap3479 A P mx) (pw b (num M 5)):=by
 let b:=A.add n (num M 2)
 dsimp only
 have hn:leP A n b:=add_ge_left A _ _
 have hb2:leP A (num M 2) b:=add_ge_right A C _ _
 have hb1:leP A (oneA A) b:=by
   have h:oneA A=num M 1:=(zero_add A C _).symm
   rw [h]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) hb2
 have hmx:=le_trans A C _ _ _ hm hn
 have hthree:=mul_mono_left A C _ _ (num M 3) hmx
 have htwelve:=mul_mono_left A C (oneA A) b (num M 12) hb1
 rw [show oneA A=A.succ A.zero from rfl,mul_one A C] at htwelve
 have hunit:leP A (unitCap3479 A P mx) (A.mul (num M 15) b):=by
   unfold unitCap3479
   rw [numAdd2973 A P 3 12]
   rw [mul_comm A C (A.add (num M 3) (num M 12)) b,mul_add A C,
       mul_comm A C b (num M 3),mul_comm A C b (num M 12)]
   exact addMono3479 A P _ _ _ _ hthree htwelve
 have h16:leP A (num M 16) (pw b (num M 4)):=by
   rw [←powerTwoFour3503 A P]
   exact powerBaseMono3321 A P _ _ _ hb2
 have h15:=le_trans A C _ _ _ (numMono2965 A P 15 16 (by decide)) h16
 have hmul:=mul_mono_left A C _ _ b h15
 rw [mul_comm A C b (num M 15)] at hmul
 have hpow:pw b (num M 5)=A.mul b (pw b (num M 4)):=by rw [numSucc2973 A P 4,power_succ]
 rw [hpow]
 exact le_trans A C _ _ _ hunit hmul

-- A uniform genuine PA polynomial query-window bound independent of
-- the number or signs of represented successive greedy choices.
include P in
theorem queryPolynomial3503(n mx:A.α)(hm:leP A mx n):
 let b:=A.add n (num M 2)
 leP A (A.add (queryCap3479 A P n mx mx) (num M 2)) (pw b (num M 7)):=by
 let b:=A.add n (num M 2)
 dsimp only
 have hn:leP A n b:=add_ge_left A _ _
 have hm':leP A mx b:=le_trans A C _ _ _ hm hn
 have h2:leP A (num M 2) b:=add_ge_right A C _ _
 have h1:leP A (oneA A) b:=by
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) h2
 have hU:=unitPolynomial3503 A P n mx hm
 have hprod:leP A (A.mul (unitCap3479 A P mx) mx) (pw b (num M 6)):=by
   rw [numSucc2973 A P 5,power_succ,mul_comm A C b _]
   exact mulMono3479 A P _ _ _ _ hU hm'
 have hp6:leP A b (pw b (num M 6)):=by
   have hh:=powerExpMono3321 A P b (oneA A) (num M 6) h1 (by
       rw [show oneA A=num M 1 from (zero_add A C _).symm];exact numMono2965 A P 1 6 (by decide))
   rwa [power_one A P] at hh
 have hsum:leP A (A.add b (A.mul (unitCap3479 A P mx) mx))
     (A.add (pw b (num M 6)) (pw b (num M 6))):=addMono3479 A P _ _ _ _ hp6 hprod
 have htwo:A.mul (num M 2) (pw b (num M 6))=A.add (pw b (num M 6)) (pw b (num M 6)):=by
   rw [mul_comm A C,numSucc2973 A P 1,(C).mulS,numSucc2973 A P 0,(C).mulS,
       show num M 0=A.zero from rfl,(C).mul0,zero_add A C]
 have hlast:=mulMonoRight3479 A P (num M 2) b (pw b (num M 6)) h2
 rw [←htwo] at hsum
 rw [numSucc2973 A P 6,power_succ]
 apply le_trans A C _ _ _ _ hlast
 unfold queryCap3479
 change leP A (A.add (A.add n (A.mul (unitCap3479 A P mx) mx)) (num M 2)) _
 rw [add_assoc A C,add_comm A C (A.mul (unitCap3479 A P mx) mx) (num M 2),←add_assoc A C]
 exact hsum

-- All genuine original source responses to the actual greedy query
-- are bounded by the polynomial with internal exponent 7*d.
include P in
theorem sourcePolynomial3503(e d U N n mx:A.α)
 (hm:leP A mx n)(hsolve:∀z,¬NumericBad A P e d z)
 (hU:@RawHead3331 M U N)
 (hQ:leP A (A.mul (nv M 3) N) (queryCap3479 A P n mx mx)):
 ∃q b rawlen t W,∃ans:Bool,
  Eval M (stepEnvI M q b rawlen t A.zero A.zero) (stringsI M e W U) (firstRecord ans)∧
  leP A t (pw (A.add n (num M 2)) (A.mul (num M 7) d))∧
  (if ans then NumericSat A P U else ¬NumericSat A P U):=by
 obtain ⟨q,b,k,t,W,ans,hrec,_,_,ht,hans⟩:=sourceWindow3495 A P e d U N (queryCap3479 A P n mx mx) hsolve hU hQ
 have hbase:=queryPolynomial3503 A P n mx hm
 have hbase':leP A (A.add (queryCap3479 A P n mx mx) (twoA A)) (pw (A.add n (num M 2)) (num M 7)):=by
   rw [show twoA A=num M 2 from by rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _];rfl]
   exact hbase
 have hp:=powerBaseMono3321 A P _ _ d hbase'
 rw [←powerCompose3321 A P (num M 7) d (A.add n (num M 2))] at hp
 exact ⟨q,b,k,t,W,ans,hrec,le_trans A C _ _ _ ht hp,hans⟩

#print axioms powerTwoFour3503
#print axioms unitPolynomial3503
#print axioms queryPolynomial3503
#print axioms sourcePolynomial3503
end ATG.PAResearch.ROOT3503
