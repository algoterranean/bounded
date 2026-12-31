import SetupCost3519
import SourceForGreedy3519
namespace ATG.PAResearch.ROOT3519
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3495 ATG.PAResearch.ROOT3503 ATG.PAResearch.ROOT3431
open ATG.PAResearch.Z3443 ATG.PAResearch.L2573 ATGPaperIIIV0Arith
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

noncomputable def wholeExponent3519(degree:A.α):A.α:=
 A.add (num M 8) (A.add (callExponent3511 A P degree) (callExponent3511 A P degree))
noncomputable def wholeOther3519(N cap degree:A.α):A.α:=
 other3519 A P (A.mul (nv M 3) N) (A.succ cap) degree

include P in
theorem rightScale3519(k:Nat)(a x:A.α)(ha:leP A a x):
 leP A (A.mul a (num M k)) (A.mul (num M k) x):=by
 rw [mul_comm A C a _]
 exact mul_mono_left A C _ _ _ ha

-- Uniform externally fixed arithmetic polynomial in the actual input
-- length and *internally* quantified source exponent. This bounds the
-- genuine wholeBudget including width setup, scratch/query tape reserve,
-- all signed query calls and the final terminal metadata walk.
include P in
theorem wholeBudgetPolynomial3519(N cap degree:A.α)
 (hmx:leP A (A.succ cap) N):
 let n:=A.mul (nv M 3) N
 leP A (wholeBudget3495 A P N cap (wholeOther3519 A P N cap degree))
    (pw (A.add n (num M 2)) (wholeExponent3519 A P degree)):=by
 let n:=A.mul (nv M 3) N
 let mx:=A.succ cap
 let b:=A.add n (num M 2)
 let e:=callExponent3511 A P degree
 let y:=pw b e
 let z:=A.mul y y
 have hnEq:n=A.mul N (num M 3):=by unfold n;rw [numNV3085 A P,mul_comm A C]
 have hNn:leP A N n:=by
   rw [hnEq]
   have hh:=mulMonoRight3479 A P (num M 1) (num M 3) N (numMono2965 A P 1 3 (by decide))
   rw [show num M 1=oneA A from zero_add A C _,one_mul A C,mul_comm A C (num M 3) N] at hh
   exact hh
 have hmn:leP A mx n:=le_trans A C _ _ _ hmx hNn
 have hnb:leP A n b:=add_ge_left A _ _
 have hb2:leP A (num M 2) b:=add_ge_right A C _ _
 have hb1:leP A (oneA A) b:=by
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) hb2
 have he7:leP A (num M 7) e:=by
   unfold e callExponent3511
   exact le_trans A C _ _ _ (numMono2965 A P 7 11 (by decide)) (add_ge_left A _ _)
 have hby:leP A b y:=by
   have h:=powerExpMono3321 A P b (oneA A) e hb1 (le_trans A C _ _ _ (by
     rw [show oneA A=num M 1 from (zero_add A C _).symm];exact numMono2965 A P 1 7 (by decide)) he7)
   rwa [power_one A P] at h
 have hy:leP A (oneA A) y:=le_trans A C _ _ _ hb1 hby
 have hyz:leP A y z:=by
   have h:=mul_mono_left A C (oneA A) y y hy
   change leP A (A.mul y (A.succ A.zero)) z at h
   rwa [mul_one A C] at h
 have hz:=le_trans A C _ _ _ hy hyz
 have hNyb:=le_trans A C _ _ _ hNn (le_trans A C _ _ _ hnb hby)
 have hnY:=le_trans A C _ _ _ hnb hby
 have hmY:=le_trans A C _ _ _ hmn hnY
 have hqy:leP A (queryCap3479 A P n mx mx) y:=by
   have hbq:=queryPolynomial3503 A P n mx hmn
   exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ hbq
     (powerExpMono3321 A P b (num M 7) e hb1 he7))
 have h45:leP A (wrapperCap3479 A P n mx) (A.mul (num M 48) y):=by
   unfold wrapperCap3479
   exact scaleSum3511 A P 2 46 _ _ y (rightScale3519 A P 2 _ _ hmY)
     (scaleSum3511 A P 2 44 _ _ y (rightScale3519 A P 2 _ _ hqy)
       (scaleSum3511 A P 9 35 _ _ y (rightScale3519 A P 9 _ _ hmY) (scaleConst3511 A P 35 y hy)))
 have hflip:leP A (flipCap3479 A P n mx) (A.mul (num M 41) y):=by
   unfold flipCap3479 flipElapsed3479
   exact scaleSum3511 A P 2 39 _ _ y (rightScale3519 A P 2 _ _ hqy)
     (scaleSum3511 A P 6 33 _ _ y (rightScale3519 A P 6 _ _ hmY) (scaleConst3511 A P 33 y hy))
 have hother:leP A (other3519 A P n mx degree) (A.mul (num M 42) y):=
   scaleSum3511 A P 1 41 _ _ y (scaleOne3519 A P y y (le_refl A C _)) hflip
 have hloop:leP A (A.mul (A.add (wrapperCap3479 A P n mx) (other3519 A P n mx degree)) mx)
      (A.mul (num M 90) z):=by
   exact scaleProduct3519 A P 90 1 _ _ y y (scaleSum3511 A P 48 42 _ _ y h45 hother) (scaleOne3519 A P mx y hmY)
 have hsetup:leP A (grammarSetupBound3443 A P N) (A.mul (num M 18) z):=
   setupCost3519 A P N n y hNyb hnY hy hnEq
 have hterm:leP A (A.add (A.mul mx (num M 2)) (num M 3)) (A.mul (num M 5) z):=
   scaleSum3511 A P 2 3 _ _ z (rightScale3519 A P 2 _ _ (le_trans A C _ _ _ hmY hyz))
     (scaleConst3511 A P 3 z hz)
 have hTapes:leP A (tapeCap3479 A P n mx) (A.mul (num M 4) z):=by
   unfold tapeCap3479 queryBase3431
   exact scaleSum3511 A P 3 1 _ _ z (scaleSucc3511 A P 2 _ z (scaleSucc3511 A P 1 _ z
     (scaleOne3519 A P mx z (le_trans A C _ _ _ hmY hyz)) hz) hz)
     (scaleOne3519 A P _ z (le_trans A C _ _ _ hqy hyz))
 have hwhole:leP A (wholeBudget3495 A P N cap (wholeOther3519 A P N cap degree)) (A.mul (num M 117) z):=
   scaleSum3511 A P 113 4 _ _ z (scaleSum3511 A P 108 5 _ _ z
     (scaleSum3511 A P 18 90 _ _ z hsetup hloop) hterm) hTapes
 have h117:leP A (num M 117) (pw b (num M 8)):=le_trans A C _ _ _
   (numMono2965 A P 117 256 (by decide)) (by
     rw [←show pw (num M 2) (num M 8)=num M 256 from twoPowNumeral3511 A P 8]
     exact powerBaseMono3321 A P _ _ _ hb2)
 change leP A (wholeBudget3495 A P N cap (wholeOther3519 A P N cap degree)) (pw b (A.add (num M 8) (A.add e e)))
 rw [power_add A P (num M 8) (A.add e e) b,power_add]
 exact le_trans A C _ _ _ hwhole (mulMonoRight3479 A P _ _ _ h117)

#print axioms rightScale3519
#print axioms wholeBudgetPolynomial3519
end ATG.PAResearch.ROOT3519
