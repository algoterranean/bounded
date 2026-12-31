import RunOuter3537
import MissExecution3482
namespace ATG.PAResearch.A3537
open ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem outerPrefix3537(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (count a z K:A.α)
 (h0:beta E a z A.zero=A.zero)
 (hedges:∀j,ltP A j count→∃L,ActualClause3474 A P F m (beta E a z j) L∧beta E a z (A.succ j)=A.add (beta E a z j) L)
 (hK:leP A K count)
 (hNames:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width)
 (hHit:∀j L,ltP A j K→ActualClause3474 A P F m (beta E a z j) L→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 OuterFrame3474 A P outside K (beta E a z K) (N q) (N b) (A.mul (N 3) m) T origin W i width F m:=by
 let n:=A.mul (N 3) m
 let ρ:=outerExecEnv3474 A K a z (N q) (N b) n T origin W i width F m
 have hb:feval E (Arithmetic.push A.zero ρ) (outerExecD3474 outside):=by
   apply (outerExecExact3474 A P outside _ K a z (N q) (N b) n T origin W i width F m).mpr
   intro _
   rw [h0]
   refine ⟨i,add_ge_left A _ _,false,false,?_,?_,hBase⟩
   · simp
   · constructor
     · intro h;cases h
     · rintro ⟨s,L,hs,_,_⟩;exact False.elim (not_lt_zero A C s hs)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (outerExecD3474 outside)):
   feval E (Arithmetic.push (A.succ k) ρ) (outerExecD3474 outside):=by
   apply (outerExecExact3474 A P outside _ K a z (N q) (N b) n T origin W i width F m).mpr
   intro hle
   have hlt:ltP A k K:=(succ_le_lt A C _ _).mp hle
   let d:=beta E a z k
   obtain ⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩:=(outerExecExact3474 A P outside k K a z (N q) (N b) n T origin W i width F m).mp hk (lt_le A _ _ hlt)
   obtain ⟨L,hAct,hNext⟩:=hedges k (lt_le_trans A C _ _ _ hlt hK)
   have hPay:=outerBudget3474 A P i r d L hr hAct.1
   have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L))) T:=
     le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct.2.1)) hBudget
   have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L))) T:=by
     rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
   obtain ⟨r',ip,hit,cap',hh,hc,hrow,hip,hf⟩:=actualClause3537 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L w width T origin r W (hNames d L hAct.2.2) hAct.2.2 hTrace hMachine.clause hMachine.close hWidth hTape hFrame (hMachine.openToken seen cap) hp
   have hh':hit=true:=hh.mpr (hHit k L hlt hAct)
   have hCap':cap'=true↔CapPrefix3474 A P F m (A.add d L) width:=
     hc.trans ((or_congr hCap Iff.rfl).trans (capUpdate3474 A P F m d L width hAct).symm)
   rw [hNext]
   refine ⟨r',le_trans A C _ _ _ hrow hPay,true,cap',?_,hCap',?_⟩
   · simp [(C).noZero k]
   · simp only [hh',if_true,hip hh'] at hf
     exact hf
 exact (outerExecExact3474 A P outside K K a z (N q) (N b) n T origin W i width F m).mp
   (expanded_induction A C (outerExecD3474 outside) ρ hb hs K) (le_refl A C _)


include P in
theorem firstMissExecution3537(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width)
 (hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
    ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 ∃r ip,leP A r (A.add i (A.mul (N 10) m))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 228) ip A.zero:=by
 obtain ⟨count,a,z,h0,hEnd,hedges⟩:=outerWalk3474 A P F m hGrammar
 obtain ⟨t,L,hg,hm⟩:=hBad
 have hAct:=gramClauseBound3474 A P F m t L hg
 obtain ⟨j,hj,hEq⟩:=outerCovered3482 A P F m count a z t L h0 hEnd hedges hAct
 have hjBad:BadClause3482 A P a z F m w j:=⟨L,hEq ▸ hAct,hEq ▸ hm⟩
 obtain ⟨k,hkj,hkBad,hpre⟩:=leastMiss3482 A P a z F m w j hjBad
 have hkc:ltP A k count:=le_lt_trans A C _ _ _ hkj hj
 have hHit(j' L':A.α)(hj':ltP A j' k)
   (hh:ActualClause3474 A P F m (beta E a z j') L'):
   RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j') L') (fun j=>(M).bit j w):=by
   by_contra hn;exact hpre j' hj' ⟨L',hh,hn⟩
 obtain ⟨r,hr,seen,cap,_,_,hFrame⟩:=outerPrefix3537 A P raw q b inside outside F m w width T origin i W
   count a z k h0 hedges (lt_le A _ _ hkc) hNames hHit hTrace hMachine hWidth hTape hBase hBudget
 let d:=beta E a z k
 obtain ⟨L',hAct',hMiss⟩:=hkBad
 have hPay:=outerBudget3474 A P i r d L' hr hAct'.1
 have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L'))) T:=
   le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1)) hBudget
 have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L'))) T:=by
   rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
 obtain ⟨r',ip,hit,cap',hh,_,hrow,_,hf⟩:=actualClause3537 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
   inside (outside true) cap (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
   F m d L' w width T origin r W (hNames d L' hAct'.2.2) hAct'.2.2 hTrace hMachine.clause hMachine.close hWidth hTape hFrame (hMachine.openToken seen cap) hp
 have hFalse:hit=false:=by
   cases h:hit
   · rfl
   · exact False.elim (hMiss (hh.mp h))
 have hFinal:leP A r' (A.add i (A.mul (N 10) m)):=
   le_trans A C _ _ _ (le_trans A C _ _ _ hrow hPay) (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1))
 exact ⟨r',ip,hFinal,by simpa only [hFalse,Bool.false_eq_true,if_false] using hf⟩

#print axioms outerPrefix3537
#print axioms firstMissExecution3537
end ATG.PAResearch.A3537
