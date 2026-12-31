import RunUnsafe3545
import MalformedModes3553
namespace ATG.PAResearch.A3561
open ATG.PAResearch.L3490 ATG.PAResearch.A3537 ATG.PAResearch.A3545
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

include P in
theorem unsafePrefix3561(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (count a z j:A.α)
 (h0:beta E a z A.zero=A.zero)
 (hedges:∀k,ltP A k count→∃L,ActualClause3474 A P F m (beta E a z k) L∧beta E a z (A.succ k)=A.add (beta E a z k) L)
 (hj:ltP A j count)(hjBad:Unsafe3490 A P a z F m w width j)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)(hShort:ShortMachine3545 raw q b inside)(h228:228<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 ∃r ip head,leP A r (A.add i (A.mul (N 10) m))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 228) ip head:=by
 classical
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

-- Either an arbitrary actual complete-clause prefix is safe, or its
-- internally first unsafe clause is physically rejected. No whole raw
-- grammar premise. Even later malformed suffix cannot yield earlier YES.
include P in
theorem prefixSafeOrReset3561(raw:List Bool)(F m w width T origin i W count a z:A.α)
 (h0:beta E a z A.zero=A.zero)
 (hedges:∀k,ltP A k count→∃L,ActualClause3474 A P F m (beta E a z k) L∧beta E a z (A.succ k)=A.add (beta E a z k) L)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw 2202 12 fullInside3537 fullOutside3537)
 (hShort:ShortMachine3545 raw 2202 12 fullInside3537)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N 2202) (N 12) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T origin i W (N (fullOutside3537 false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 OuterFrame3474 A P fullOutside3537 count (beta E a z count) (N 2202) (N 12) (A.mul (N 3) m) T origin W i width F m∨
 ∃r ip head,leP A r (A.add i (A.mul (N 10) m))∧
 EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T origin r W (N 228) ip head∧
 (∀j,leP A j r→¬(M).bit (stateAtI M (N 2202) (N 12) (A.mul (N 3) m) T j (N 2202)) W):=by
 classical
 by_cases hb:∃j,ltP A j count∧Unsafe3490 A P a z F m w width j
 · obtain ⟨j,hj,hb⟩:=hb
   obtain ⟨r,ip,head,hr,hf⟩:=unsafePrefix3561 A P raw 2202 12 fullInside3537 fullOutside3537 F m w width T origin i W
     count a z j h0 hedges hj hb hTrace hMachine hShort (by decide) hWidth hTape hBase hBudget
   exact Or.inr ⟨r,ip,head,hr,hf,resetNoEarlierYes3545 A P raw _ T origin r ip head W F hTrace (le_trans A C _ _ _ hr hBudget) hf⟩
 · apply Or.inl
   have hHit(j L:A.α)(hj:ltP A j count)(hh:ActualClause3474 A P F m (beta E a z j) L):
      RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) (fun j=>(M).bit j w):=by
      by_contra hn;exact hb ⟨j,hj,L,hh,Or.inl hn⟩
   have hNames(j L:A.α)(hj:ltP A j count)(hh:ActualClause3474 A P F m (beta E a z j) L)
       (j' a' p:A.α)(hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) j' a' p):ltP A a' width:=by
      by_contra hn
      exact hb ⟨j,hj,L,hh,Or.inr ⟨j',a',p,hl,not_lt_le A C _ _ hn⟩⟩
   exact outerPrefixRange3545 A P raw 2202 12 fullInside3537 fullOutside3537 F m w width T origin i W count a z count h0 hedges
      (le_refl A C _) hNames hHit hTrace hMachine hWidth hTape hBase hBudget

#print axioms unsafePrefix3561
#print axioms prefixSafeOrReset3561
end ATG.PAResearch.A3561
