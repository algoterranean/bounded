import StageCap3543
import RoundBudget3535
import CallPolynomial3511
import StageSum3338
namespace ATG.PAResearch.ROOT3551
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338 ATG.PAResearch.L3261
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3511
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval beta)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "N" => ATG.PAResearch.NativeDynamic2957.num M
local notation "pw" => powRun A P

-- D3524 exact standard preparation is 2x+s+2n+B+12,
-- i.e. 2x+s+3B+8 (B=n+2). ROOT3535 gives cumulative
-- conditional divide budget 9x+5h. Cleanup ≤2B+4.
noncomputable def watchCost3551(x s B h:A.α):A.α:=
 A.add (A.add (A.add (A.mul (N 2) x) s) (A.add (A.mul (N 3) B) (N 8)))
   (A.add (A.add (A.mul (N 9) x) (A.mul (N 5) h)) (A.add (A.mul (N 2) B) (N 4)))

include P in
theorem twoNumeral3551:twoA A=N 2:=by
 rw [numSucc2973 A P 1,show N 1=oneA A from zero_add A C _];rfl

-- All inputs to one watchdog stage, including the first rejected
-- stage S+2, fit the common scale Q=S+B.
include P in
theorem stageScale3551(n h s x:A.α)(hh:leP A (oneA A) h)
 (hs:leP A s (A.add (pw (A.add n (twoA A)) h) (twoA A)))
 (hx:leP A x s):
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 leP A (twoA A) Q ∧ leP A x Q ∧ leP A s Q ∧ leP A B Q∧leP A h Q:=by
 dsimp only
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 have hb:leP A (twoA A) B:=add_ge_right A C _ _
 have hBQ:leP A B Q:=add_ge_right A C _ _
 have hsQ:leP A s Q:=le_trans A C _ _ _ hs (add_mono_left A C _ _ S hb)
 have hS:leP A h S:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C h))
   (powerGraphLower2933 A P B h _ hb ((powRun_graph A P _ _ _).mpr rfl))
 exact ⟨le_trans A C _ _ _ hb hBQ,le_trans A C _ _ _ hx hsQ,hsQ,hBQ,
   le_trans A C _ _ _ hS (add_ge_left A _ _)⟩

include P in
theorem watchCostLinear3551(x s B h Q:A.α)
 (hQ:leP A (oneA A) Q)(hx:leP A x Q)(hs:leP A s Q)(hb:leP A B Q)(hh:leP A h Q):
 leP A (watchCost3551 A P x s B h) (A.mul (N 34) Q):=by
 have hc(k:Nat):leP A (N k) (A.mul (N k) Q):=by
   have hp:=mul_mono_left A C _ _ (N k) hQ
   rw [show oneA A=A.succ A.zero from rfl,mul_one A C] at hp
   exact hp
 have h1:leP A s (A.mul (N 1) Q):=by
   rw [show N 1=oneA A from zero_add A C _,one_mul A C];exact hs
 have h2:=ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ (mul_mono_left A C _ _ (N 2) hx) h1
 have h3:=ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ (mul_mono_left A C _ _ (N 3) hb) (hc 8)
 have h4:=ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ (mul_mono_left A C _ _ (N 9) hx) (mul_mono_left A C _ _ (N 5) hh)
 have h5:=ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ (mul_mono_left A C _ _ (N 2) hb) (hc 4)
 have h6:=ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ (ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ h2 h3) (ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ h4 h5)
 unfold watchCost3551
 -- coefficient total = 2+1+3+8+9+5+2+4 = 34
 have combine (a b:Nat):A.add (A.mul (N a) Q) (A.mul (N b) Q)=A.mul (N (a+b)) Q:=by
   rw [←add_mul A C,←numAdd2973 A P]
 rw [combine 2 1,combine 3 8,combine 9 5,combine 2 4,combine 3 11,combine 14 6,combine 14 20] at h6
 exact h6

include P in
theorem watchCostPolynomial3551(n h s x:A.α)(hh:leP A (oneA A) h)
 (hs:leP A s (A.add (pw (A.add n (twoA A)) h) (twoA A)))
 (hx:leP A x s):
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 leP A (watchCost3551 A P x s B h) (pw Q (N 7)):=by
 dsimp only
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 obtain ⟨h2,hxQ,hsQ,hBQ,hhQ⟩:=stageScale3551 A P n h s x hh hs hx
 have h2':leP A (N 2) Q:=by rw [←twoNumeral3551 A P];exact h2
 have hQ:leP A (oneA A) Q:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) h2
 have hlin:=watchCostLinear3551 A P x s B h Q hQ hxQ hsQ hBQ hhQ
 have h64:leP A (N 34) (pw Q (N 6)):=by
   have h:=powerBaseMono3321 A P (N 2) Q (N 6) h2'
   rw [twoPowNumeral3511 A P] at h
   exact le_trans A C _ _ _ (numMono2965 A P 34 64 (by decide)) h
 have hp:=mul_mono_left A C _ _ Q h64
 rw [mul_comm A C Q (N 34),←power_succ,←numSucc2973 A P 6] at hp
 exact le_trans A C _ _ _ hlin hp

-- Add the stage's genuine O work to the watchdog cost and absorb them
-- into one common exponent. The stage's elapsed-bound premise is
-- explicit; it must still come from the physical compiler.
include P in
theorem stagePlusWatch3551(n h c s x elapsed:A.α)(hh:leP A (oneA A) h)
 (hs:leP A s (A.add (pw (A.add n (twoA A)) h) (twoA A)))
 (hx:leP A x s)
 (he:leP A elapsed (pw (A.add (pw (A.add n (twoA A)) h) (A.add n (twoA A))) c)):
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 leP A (A.add elapsed (watchCost3551 A P x s B h)) (pw Q (A.succ (A.add c (N 7)))):=by
 dsimp only
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 let C7:=A.add c (N 7)
 obtain ⟨h2,_,_,_,_⟩:=stageScale3551 A P n h s x hh hs hx
 have hQ:leP A (oneA A) Q:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) h2
 have he':leP A elapsed (pw Q C7):=le_trans A C _ _ _ he
   (powerExpMono3321 A P Q c C7 hQ (add_ge_left A _ _))
 have hw':leP A (watchCost3551 A P x s B h) (pw Q C7):=le_trans A C _ _ _
   (watchCostPolynomial3551 A P n h s x hh hs hx)
   (powerExpMono3321 A P Q (N 7) C7 hQ (add_ge_right A C _ _))
 have hadd:=ATG.PAResearch.L2581.add_mono₂ A P _ _ _ _ he' hw'
 have hmul:=mul_mono_left A C _ _ (pw Q C7) h2
 rw [mul_comm A C (pw Q C7) (twoA A),two_mul A C,mul_comm A C (pw Q C7) Q,←power_succ] at hmul
 exact le_trans A C _ _ _ hadd hmul

-- Complete timeline through up to S+2 stages, including cutoff.
-- beta records are genuine supplied internal stage elapsed counters,
-- with each increment bounded by the preceding stage+watch theorem.
include P in
theorem completeStageBudget3551(n h c a b:A.α)(hh:leP A (oneA A) h)
 (hzero:beta E a b A.zero=A.zero)
 (hstep:∀k,ltP A k (A.add (pw (A.add n (twoA A)) h) (twoA A))→
   leP A (beta E a b (A.succ k)) (A.add (beta E a b k)
    (pw (A.add (pw (A.add n (twoA A)) h) (A.add n (twoA A))) (A.succ (A.add c (N 7)))))):
 leP A (beta E a b (A.add (pw (A.add n (twoA A)) h) (twoA A)))
   (pw (A.add n (twoA A)) (A.mul (A.succ h) (A.succ (A.succ (A.add c (N 7)))))):=by
 let B:=A.add n (twoA A)
 let S:=pw B h
 let Q:=A.add S B
 let d:=A.succ (A.add c (N 7))
 have h2:leP A (twoA A) B:=add_ge_right A C _ _
 have hSQ:leP A (A.add S (twoA A)) Q:=add_mono_left A C _ _ S h2
 have hs:=stageSum3338 A P (A.add S (twoA A)) a b (pw Q d) hzero hstep
 have hmul:=mul_mono_left A C _ _ (pw Q d) hSQ
 rw [mul_comm A C (pw Q d) (A.add S (twoA A)),mul_comm A C (pw Q d) Q,←power_succ] at hmul
 exact le_trans A C _ _ _ hs (le_trans A C _ _ _ hmul
   (stageOverhead3321 A P n h (A.succ d) hh))

#print axioms twoNumeral3551
#print axioms stageScale3551
#print axioms watchCostLinear3551
#print axioms watchCostPolynomial3551
#print axioms stagePlusWatch3551
#print axioms completeStageBudget3551
end ATG.PAResearch.ROOT3551
