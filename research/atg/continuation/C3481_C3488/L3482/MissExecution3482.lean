import FirstMiss3482
namespace ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Actual first unsatisfied clause, with prior correct execution proved
-- via a literal bounded prefix induction. Candidate width sufficient
-- for every source name; original physical rejection carry, not global NO.
include P in
theorem firstMissExecution3482(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width)
 (hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
    ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 ∃r ip,leP A r (A.add i (A.mul (N 10) m))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 22) ip (M).one:=by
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
 obtain ⟨r,hr,seen,cap,_,_,hFrame⟩:=outerPrefix3482 A P raw q b inside outside F m w width T origin i W
   count a z k h0 hedges (lt_le A _ _ hkc) hNames hHit hTrace hMachine hWidth hTape hBase hBudget
 let d:=beta E a z k
 obtain ⟨L',hAct',hMiss⟩:=hkBad
 have hPay:=outerBudget3474 A P i r d L' hr hAct'.1
 have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L'))) T:=
   le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1)) hBudget
 have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L'))) T:=by
   rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
 obtain ⟨r',ip,hit,cap',hh,_,hrow,_,hf⟩:=actualClause3474 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
   inside (outside true) cap (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
   F m d L' w width T origin r W (hNames d L' hAct'.2.2) hAct'.2.2 hTrace hMachine.clause hMachine.close hWidth hTape hFrame (hMachine.openToken seen cap) hp
 have hFalse:hit=false:=by
   cases h:hit
   · rfl
   · exact False.elim (hMiss (hh.mp h))
 have hFinal:leP A r' (A.add i (A.mul (N 10) m)):=
   le_trans A C _ _ _ (le_trans A C _ _ _ hrow hPay) (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1))
 exact ⟨r',ip,hFinal,by simpa only [hFalse,Bool.false_eq_true,if_false] using hf⟩
#print axioms firstMissExecution3482
end ATG.PAResearch.L3482
