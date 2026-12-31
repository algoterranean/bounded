import OuterWalk3474
import RunPrefixRange3545
import MalformedModes3553
namespace ATG.PAResearch.A3553
open ATG.PAResearch.L3474 ATG.PAResearch.L3466 ATG.PAResearch.L3458 ATG.PAResearch.L3482 ATG.PAResearch.A3537 ATG.PAResearch.A3545
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"=>core_of_literal_PA A P
local notation "E"=>expanded A C
local notation "H"=>expanded_base A C
local notation "M"=>actual_PA_words A P
local notation "N"=>num M
local notation "J"=>num M 2

-- Exact source walk of complete clauses, even when no GlobalRawGrammar.
def outerPrefixGoodD3553:DFormula:=dand (dle (.var 1) (.var 0)) (dle (.var 0) (.var 3))
def outerPrefixStopD3553:DFormula:=.neg (.ex (actualClauseD3474 (.var 1) (.var 0) (.var 3) (.var 2)))

theorem outerPrefixGoodExact3553(F m x c:A.α):
 feval E (Arithmetic.push x (Arithmetic.push c (outerEnv3474 A F m))) outerPrefixGoodD3553↔leP A c x∧leP A x m:=by
 rw [outerPrefixGoodD3553,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
 rfl

theorem outerPrefixStopExact3553(F m x:A.α):
 feval E (Arithmetic.push x (outerEnv3474 A F m)) outerPrefixStopD3553↔
 ¬∃L,ActualClause3474 A P F m x L:=by
 unfold outerPrefixStopD3553
 change (¬∃L,feval E (Arithmetic.push L (Arithmetic.push x (outerEnv3474 A F m))) (actualClauseD3474 _ _ _ _))↔_
 simp only [actualClauseExact3474 A P]
 rfl

include P in
theorem maximalOuterWalk3553(F m:A.α):
 ∃c a b,beta E a b A.zero=A.zero∧
 (∀j,ltP A j c→∃L,ActualClause3474 A P F m (beta E a b j) L∧beta E a b (A.succ j)=A.add (beta E a b j) L)∧
 leP A (beta E a b c) m∧¬∃L,ActualClause3474 A P F m (beta E a b c) L:=by
 let ρ:=outerEnv3474 A F m
 have hb:feval E (Arithmetic.push A.zero (Arithmetic.push A.zero ρ)) outerPrefixGoodD3553:=
   (outerPrefixGoodExact3553 A P F m _ _).mpr ⟨le_refl A C _,zero_le A C _⟩
 have hs(c x:A.α)(hg:feval E (Arithmetic.push x (Arithmetic.push c ρ)) outerPrefixGoodD3553)
   (hn:¬feval E (Arithmetic.push x ρ) outerPrefixStopD3553):
   ∃y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) outerEdgeD3474∧
    feval E (Arithmetic.push y (Arithmetic.push (A.succ c) ρ)) outerPrefixGoodD3553:=by
   obtain ⟨hc,hxm⟩:=(outerPrefixGoodExact3553 A P F m x c).mp hg
   have he:∃L,ActualClause3474 A P F m x L:=by
     by_contra hn';exact hn ((outerPrefixStopExact3553 A P F m x).mpr hn')
   obtain ⟨L,hl⟩:=he
   have hlt:ltP A x (A.add x L):=by
     obtain ⟨d,hd⟩:=hl.1
     rw [zero_add A C] at hd
     exact ⟨d,by rw [hd]⟩
   exact ⟨A.add x L,(outerEdgeExact3474 A P F m x _).mpr ⟨L,hl,rfl⟩,
      (outerPrefixGoodExact3553 A P F m _ _).mpr ⟨(succ_le_lt A C _ _).mpr (le_lt_trans A C _ _ _ hc hlt),hl.2.1⟩⟩
 obtain ⟨c,a,b,hc,h0,he,hg,hstop⟩:=walkExists3466 A P outerEdgeD3474 outerPrefixGoodD3553 outerPrefixStopD3553 ρ hb hs m
 have hf:leP A c (beta E a b c)∧leP A (beta E a b c) m:=(outerPrefixGoodExact3553 A P F m _ _).mp hg
 refine ⟨c,a,b,h0,fun j hj=>(outerEdgeExact3474 A P F m _ _).mp (he j hj),hf.2,?_⟩
 rcases hstop with h|h
 · exact (outerPrefixStopExact3553 A P F m _).mp h
 · have hEq:beta E a b c=m:=le_antisymm A C _ _ hf.2 (h ▸ hf.1)
   rintro ⟨L,hL⟩
   obtain ⟨d,hd⟩:=hL.1
   rw [zero_add A C] at hd
   have hlt:ltP A (beta E a b c) (A.add (beta E a b c) L):=⟨d,by rw [hd]⟩
   exact lt_not_le A C _ _ hlt (hEq.symm ▸ hL.2.1)

-- Execute arbitrary paid complete-clause prefix then reject the first
-- nonopen token at its actual outside boundary. The source prefix may
-- be followed by wholly arbitrary raw bytes. No full grammar premise.
include P in
theorem outsideAfterPrefix3553(raw:List Bool)(F m w width T origin i W c a z:A.α)
 (h0:beta E a z A.zero=A.zero)
 (hedges:∀j,ltP A j c→∃L,ActualClause3474 A P F m (beta E a z j) L∧beta E a z (A.succ j)=A.add (beta E a z j) L)
 (hD:leP A (beta E a z c) m)
 (hNames:∀j L,ltP A j c→ActualClause3474 A P F m (beta E a z j) L→
     ∀j' a' p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) j' a' p→ltP A a' width)
 (hHit:∀j L,ltP A j c→ActualClause3474 A P F m (beta E a z j) L→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw 2202 12 fullInside3537 fullOutside3537)
 (hRows:StdBadOutside3545 raw)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N 2202) (N 12) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T origin i W (N (fullOutside3537 false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (next3_3442 A P (A.add i (A.mul (N 10) m))) T)
 (a0 a1 a2:Nat)(hA0:a0=1∨a0=2)(hA1:a1=1∨a1=2)(hA2:a2=1∨a2=2)
 (hBad:¬(a0=1∧a1=1∧a2=1))
 (hRaw:RawToken3442 A P (A.mul (N 3) m) F (tokenIp3458 A P (beta E a z c)) a0 a1 a2):
 ∃r,leP A r (next3_3442 A P (A.add i (A.mul (N 10) m)))∧
   EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T origin r W (N 228)
      (sc M (sc M (tokenIp3458 A P (beta E a z c)))) A.zero∧
   (∀j,leP A j r→¬(M).bit (stateAtI M (N 2202) (N 12) (A.mul (N 3) m) T j (N 2202)) W):=by
 let top:=A.add i (A.mul (N 10) m)
 have hp:leP A top T:=le_trans A C _ _ _ (next3Le3442 A P _) hBudget
 obtain ⟨r,hr,seen,cap,_,_,hf⟩:=outerPrefixRange3545 A P raw 2202 12 fullInside3537 fullOutside3537 F m w width T origin i W c a z c h0 hedges
    (le_refl A C _) hNames hHit hTrace hMachine hWidth hTape hBase hp
 have hrTop:leP A r top:=le_trans A C _ _ _ hr (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hD))
 have hNext:leP A (next3_3442 A P r) (next3_3442 A P top):=by
   simp only [next3Add3458 A P]
   rw [add_comm A C r (N 3),add_comm A C top (N 3)]
   exact add_mono_left A C _ _ (N 3) hrTop
 have hPay:leP A (next3_3442 A P r) T:=le_trans A C _ _ _ hNext hBudget
 have hTime:ltP A (sc M (sc M r)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 have hReject:=badOutsideToken3545 A P raw seen cap a0 a1 a2 (A.mul (N 3) m) T origin r (tokenIp3458 A P (beta E a z c)) W F
   hTrace hRows hTime hA0 hA1 hA2 hBad hRaw hTape.1 hf
 exact ⟨next3_3442 A P r,hNext,hReject,resetNoEarlierYes3545 A P raw _ T origin _ _ _ W F hTrace hPay hReject⟩

#print axioms outerPrefixGoodExact3553
#print axioms outerPrefixStopExact3553
#print axioms maximalOuterWalk3553
#print axioms outsideAfterPrefix3553
end ATG.PAResearch.A3553
