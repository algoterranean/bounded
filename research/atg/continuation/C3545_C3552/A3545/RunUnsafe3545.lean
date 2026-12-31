import RunPrefixRange3545
import ShortClause3545
import FirstWide3490
namespace ATG.PAResearch.A3545
open ATG.PAResearch.L3490 ATG.PAResearch.A3537
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- At first selected out-of-range clause, derive actual opening from
-- its own grammar and original outside frame; the short proof builds
-- the least bad literal and all preceding literal boundaries itself.
include P in
theorem openingShort3545(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(seen cap:Bool)
 (F m t L w width T origin i W:A.α)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L))
 (hWide:HugeLiteral3490 A P F m t L width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)(hShort:ShortMachine3545 raw q b inside)(h228:228<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside seen cap)) (tokenIp3458 A P t) A.zero)
 (hBudget:leP A (next3_3442 A P (A.add (next3_3442 A P i) (A.mul (N 4) L))) T):
 ∃r ip,leP A r (A.add i (A.add (A.mul (N 4) L) (N 6)))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 228) ip (sc M width):=by
 let i3:=next3_3442 A P i
 let T0:=A.add i3 (A.mul (N 4) L)
 have hT0:leP A T0 T:=le_trans A C _ _ _ (next3Le3442 A P T0) hBudget
 have hStart:leP A i3 T0:=add_ge_left A _ _
 have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P i) (le_trans A C _ _ _ hStart hT0)
 obtain ⟨_,_,hOpen,_,_⟩:=hGrammar.2
 have hCode:GlobalRawCode M F m t (nv M 0):=by
   have h:=hOpen.2
   change GlobalRawCode M F m (A.add t A.zero) _ at h
   rw [(C).add0] at h;exact h
 have hRaw:=rawToken3458 A P F m t 0 hCode
 have hFrame:=openingToken3442 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap) (inside false cap)
    (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
    (A.mul (N 3) m) T origin i (tokenIp3458 A P t) W F hTrace hTime hRaw hTape.1 hBase (hMachine.openToken seen cap)
 have hFrame':EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i3 W (N (inside false cap))
   (tokenIp3458 A P (A.succ t)) A.zero:=by
   rw [tokenIpNext3458 A P];exact hFrame
 obtain ⟨g,hg,K,hK,hBad,hRange⟩:=firstWide3490 A P F m t L width hGrammar hWide
 obtain ⟨r,ip,hr,hf⟩:=shortClause3545 A P raw q b inside cap g F m t L L w width T origin i3 W K
   hg hK hRange hBad hTrace hMachine.clause hShort h228 hWidth hTape hFrame' hT0
 have hBound:leP A r (next3_3442 A P T0):=le_trans A C _ _ _ hr (next3Le3442 A P T0)
 have hEq:next3_3442 A P T0=A.add i (A.add (A.mul (N 4) L) (N 6)):=clausePayEq3474 A P i L
 exact ⟨r,ip,hEq ▸ hBound,hf⟩

-- Actual first unsafe clause (miss OR variable too large). Every
-- preceding clause is proved both all-hit and in range; whole
-- execution starts at one actual original outside frame.
include P in
theorem unsafeExecution3545(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
    (¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w)∨HugeLiteral3490 A P F m t L width))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)(hShort:ShortMachine3545 raw q b inside)(h228:228<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 ∃r ip head,leP A r (A.add i (A.mul (N 10) m))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 228) ip head:=by
 classical
 obtain ⟨count,a,z,h0,hEnd,hedges⟩:=outerWalk3474 A P F m hGrammar
 obtain ⟨t,L,hg,hm⟩:=hBad
 have hAct:=gramClauseBound3474 A P F m t L hg
 obtain ⟨j,hj,hEq⟩:=outerCovered3482 A P F m count a z t L h0 hEnd hedges hAct
 have hjBad:Unsafe3490 A P a z F m w width j:=⟨L,hEq ▸ hAct,hEq ▸ hm⟩
 obtain ⟨k,hkj,hBad',hpre⟩:=leastUnsafe3490 A P a z F m w width j hjBad
 have hkc:ltP A k count:=le_lt_trans A C _ _ _ hkj hj
 have hHit(j' L':A.α)(hj':ltP A j' k)
   (hh:ActualClause3474 A P F m (beta E a z j') L'):
   RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j') L') (fun j=>(M).bit j w):=by
   by_contra hn;exact hpre j' hj' ⟨L',hh,Or.inl hn⟩
 have hNames(j' L':A.α)(hj':ltP A j' k)(hh:ActualClause3474 A P F m (beta E a z j') L')
   (j'' a' p:A.α)(hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j') L') j'' a' p):ltP A a' width:=by
   by_contra hn
   exact hpre j' hj' ⟨L',hh,Or.inr ⟨j'',a',p,hl,not_lt_le A C _ _ hn⟩⟩
 obtain ⟨r,hr,seen,cap,_,_,hFrame⟩:=outerPrefixRange3545 A P raw q b inside outside F m w width T origin i W
   count a z k h0 hedges (lt_le A _ _ hkc) hNames hHit hTrace hMachine hWidth hTape hBase hBudget
 let d:=beta E a z k
 obtain ⟨L',hAct',hUnsafe⟩:=hBad'
 have hPay:=outerBudget3474 A P i r d L' hr hAct'.1
 have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L'))) T:=
   le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1)) hBudget
 have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L'))) T:=by
   rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
 have hPayM:leP A (A.add r (A.add (A.mul (N 4) L') (N 6))) (A.add i (A.mul (N 10) m)):=
   le_trans A C _ _ _ hPay (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1))
 by_cases hWide:HugeLiteral3490 A P F m d L' width
 · obtain ⟨r',ip,hr',hf⟩:=openingShort3545 A P raw q b inside outside seen cap F m d L' w width T origin r W
     hAct'.2.2 hWide hTrace hMachine hShort h228 hWidth hTape hFrame hp
   exact ⟨r',ip,sc M width,le_trans A C _ _ _ hr' hPayM,hf⟩
 · have hMiss:=hUnsafe.resolve_right hWide
   have hRange(j'' a' p:A.α)(hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) d L') j'' a' p):ltP A a' width:=by
     by_contra hn;exact hWide ⟨j'',a',p,hl,not_lt_le A C _ _ hn⟩
   obtain ⟨r',ip,hit,cap',hh,_,hrow,_,hf⟩:=actualClause3537 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L' w width T origin r W hRange hAct'.2.2 hTrace hMachine.clause hMachine.close hWidth hTape hFrame (hMachine.openToken seen cap) hp
   have hFalse:hit=false:=by
     cases h:hit
     · rfl
     · exact False.elim (hMiss (hh.mp h))
   exact ⟨r',ip,A.zero,le_trans A C _ _ _ hrow hPayM,by simpa only [hFalse,Bool.false_eq_true,if_false] using hf⟩
#print axioms openingShort3545
#print axioms unsafeExecution3545
end ATG.PAResearch.A3545
