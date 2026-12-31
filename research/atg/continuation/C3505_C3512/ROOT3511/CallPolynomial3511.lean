import CallCost3511
import QueryPolynomial3503
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3321 ATG.PAResearch.L2573
open ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3503
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

-- The fixed 2048 reserve coefficient absorbs 1100 without evaluating a
-- nonstandard exponent; 2^11 is an ordinary numeral calculation.
include P in
theorem twoPowNumeral3511(k:Nat):pw (num M 2) (num M k)=num M (2^k):=by
 induction k with
 | zero=>rw [show num M 0=A.zero from rfl,power_zero];exact (zero_add A C _).symm
 | succ k ih=>rw [numSucc2973 A P k,power_succ,ih,←numMul2981 A P 2 (2^k),Nat.pow_succ,Nat.mul_comm (2^k) 2]

include P in
theorem callPolynomial3511(n d T raw:A.α)
 (hT:leP A T (pw (A.add n (num M 2)) (A.mul (num M 7) d)))
 (hraw:leP A raw (pw (A.add n (num M 2)) (num M 7))):
 let b:=A.add n (num M 2)
 let e:=A.add (A.mul (num M 7) d) (num M 9)
 leP A (callReserve3511 A P T raw) (pw b (A.add (num M 11) (A.add e e))):=by
 let b:=A.add n (num M 2)
 let u:=A.mul (num M 7) d
 let E:=A.add u (num M 7)
 let e:=A.add u (num M 9)
 let x:=A.add (A.add T raw) (num M 2)
 have hb2:leP A (num M 2) b:=add_ge_right A C _ _
 have hb1:leP A (oneA A) b:=by
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) hb2
 have hu:leP A u E:=add_ge_left A _ _
 have h7:leP A (num M 7) E:=add_ge_right A C _ _
 have ht':leP A T (pw b E):=le_trans A C _ _ _ hT (powerExpMono3321 A P b u E hb1 hu)
 have hr':leP A raw (pw b E):=le_trans A C _ _ _ hraw (powerExpMono3321 A P b (num M 7) E hb1 h7)
 have hB:leP A b (pw b E):=by
   have h:=powerExpMono3321 A P b (oneA A) E hb1 (le_trans A C _ _ _ (by
     rw [show oneA A=num M 1 from (zero_add A C _).symm];exact numMono2965 A P 1 7 (by decide)) h7)
   rwa [power_one A P] at h
 have h2:=le_trans A C _ _ _ hb2 hB
 have hxx:leP A x (A.mul (num M 3) (pw b E)):=by
   have hx:=addMono3479 A P _ _ _ _ (addMono3479 A P _ _ _ _ ht' hr') h2
   have he:A.add (A.add (pw b E) (pw b E)) (pw b E)=A.mul (num M 3) (pw b E):=by
     rw [mul_comm A C,numSucc2973 A P 2,(C).mulS,numSucc2973 A P 1,(C).mulS,
       numSucc2973 A P 0,(C).mulS,show num M 0=A.zero from rfl,(C).mul0,zero_add A C]
   rwa [he] at hx
 have h3:leP A (num M 3) (pw b (num M 2)):=le_trans A C _ _ _
   (numMono2965 A P 3 4 (by decide)) (by
     rw [←show pw (num M 2) (num M 2)=num M 4 from twoPowNumeral3511 A P 2]
     exact powerBaseMono3321 A P _ _ _ hb2)
 have he:A.add (num M 2) E=e:=by
   change A.add (num M 2) (A.add u (num M 7))=A.add u (num M 9)
   rw [←add_assoc A C,add_comm A C (num M 2) u,add_assoc A C,←numAdd2973 A P 2 7]
 have hxpow:leP A x (pw b e):=by
   rw [←he,power_add]
   exact le_trans A C _ _ _ hxx (mulMonoRight3479 A P _ _ _ h3)
 have h1100:leP A (num M 1100) (pw b (num M 11)):=le_trans A C _ _ _
   (numMono2965 A P 1100 2048 (by decide)) (by
     rw [←show pw (num M 2) (num M 11)=num M 2048 from twoPowNumeral3511 A P 11]
     exact powerBaseMono3321 A P _ _ _ hb2)
 have hquad:=callQuadraticReserve3511 A P T raw
 change leP A (callReserve3511 A P T raw) (pw b (A.add (num M 11) (A.add e e)))
 rw [power_add A P (num M 11) (A.add e e) b,power_add]
 exact le_trans A C _ _ _ hquad (mulMono3479 A P _ _ _ _ h1100 (mulMono3479 A P _ _ _ _ hxpow hxpow))

#print axioms twoPowNumeral3511
#print axioms callPolynomial3511
end ATG.PAResearch.ROOT3511
