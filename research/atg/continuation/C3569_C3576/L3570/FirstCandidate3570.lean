import FirstMarker3562
import GrowthEnvelope3538
import FullExhaust3514
namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem allHitFirstMarker3570(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T origin i W:A.α)(hNon:m≠A.zero)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:WidthBound3482 A P F m width)(hHit:AllHit3482 A P F m w)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h22:22<q)
 (hLive:∀s∈states,s<q)(hNo:22∉states)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 ∃r,∃cap:Bool,leP A i r∧leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 (cap=true↔CapHit3482 A P F m width)∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W [22,q])∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if cap then q else 22)) (tokenIp3458 A P m) (if cap then A.zero else (M).one):=by
 have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
 obtain ⟨count,a,z,h0,hEnd,hedges⟩:=outerWalk3474 A P F m hGrammar
 have hCount:count≠A.zero:=by intro he;rw [he,h0] at hEnd;exact hNon hEnd.symm
 have hProof:=outerPrefixCovered3554 A P raw q b inside outside states F m w width T origin i W count a z count h0 hedges
   (le_refl A C _) (fun j L hj hAct=>hNames _ L hAct.2.2) (fun j L hj hAct=>hHit _ L hAct.2.2)
   hTrace hMachine hInner hClose hOpenStates hWidth hTape hBase hB
 rw [hEnd] at hProof
 obtain ⟨r,hlo,hr,hCover,seen,cap,hSeen,hCap',hFrame⟩:=hProof
 have hs:seen=true:=hSeen.mpr hCount
 rw [hs] at hFrame
 have hlt:ltP A r T:=lt_le_trans A C _ _ _ ((lt_succ_le A C _ _).mpr hr) hBudget
 have hstep:=finalMarker3442 A P raw q b (outside true cap) cap (hMachine.outsideBound true cap) h22
   (A.mul (N 3) m) T origin r W F hTrace hlt hTape.1 hFrame (hFinal cap)
 have hR:leP A (sc M r) (A.succ (A.add i (A.mul (N 10) m))):=by
   rw [scEq3005 A P]
   obtain ⟨d,hd⟩:=hr;exact ⟨d,by rw [succ_add A C,hd]⟩
 refine ⟨sc M r,cap,le_trans A C _ _ _ hlo (scLe3442 A P _),hR,hCap'.trans (capGlobal3474 A P F m width),?_,hstep⟩
 intro t hL hH
 have hT:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ hH) (le_trans A C _ _ _ hR hBudget)
 rw [scEq3005 A P] at hH
 rcases (lt_succ_cases A C _ _).mp hH with ht|he
 · exact coveredNoExit3554 A P raw q b states h22 hLive hNo _ T t W F hTrace hT (hCover t hL ht)
 · subst t
   exact coveredNoExit3554 A P raw q b states h22 hLive hNo _ T r W F hTrace hT ⟨outside true cap,(hOpenStates true cap).1,hFrame.1⟩
#print axioms allHitFirstMarker3570
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem firstMissCovered3570(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T origin i W:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:WidthBound3482 A P F m width)
 (hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
    ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T)
 (h22:22<q)(hLive:∀s∈states,s<q)(hNo:22∉states):
 ∃r ip,leP A i r∧leP A r (A.add i (A.mul (N 10) m))∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W [22,q])∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 22) ip (M).one:=by
 classical
 obtain ⟨count,a,z,h0,hEnd,hedges⟩:=outerWalk3474 A P F m hGrammar
 obtain ⟨t,L,hg,hm⟩:=hBad
 have hAct:=gramClauseBound3474 A P F m t L hg
 obtain ⟨j,hj,hEq⟩:=outerCovered3482 A P F m count a z t L h0 hEnd hedges hAct
 have hjBad:BadClause3482 A P a z F m w j:=⟨L,hEq ▸ hAct,hEq ▸ hm⟩
 obtain ⟨k,hkj,hBad',hpre⟩:=leastMiss3482 A P a z F m w j hjBad
 have hkc:ltP A k count:=le_lt_trans A C _ _ _ hkj hj
 have hHit(j' L':A.α)(hj':ltP A j' k)
   (hh:ActualClause3474 A P F m (beta E a z j') L'):
   RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j') L') (fun j=>(M).bit j w):=by
   by_contra hn;exact hpre j' hj' ⟨L',hh,hn⟩
 obtain ⟨r,hlo,hr,hCover,seen,cap,_,_,hFrame⟩:=outerPrefixCovered3554 A P raw q b inside outside states F m w width T origin i W
   count a z k h0 hedges (lt_le A _ _ hkc) (fun j L hj ha=>hNames _ L ha.2.2) hHit hTrace hMachine hInner hClose hOpenStates hWidth hTape hBase hBudget
 let d:=beta E a z k
 obtain ⟨L',hAct',hMiss⟩:=hBad'
 have hPay:=outerBudget3474 A P i r d L' hr hAct'.1
 have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L'))) T:=
   le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1)) hBudget
 have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L'))) T:=by
   rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
 have hPayM:leP A (A.add r (A.add (A.mul (N 4) L') (N 6))) (A.add i (A.mul (N 10) m)):=
   le_trans A C _ _ _ hPay (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct'.2.1))
 obtain ⟨r',ip,hit,cap',hh,_,hrowlo,hrow,_,hCover',hf⟩:=actualClauseCovered3554 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap states (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L' w width T origin r W (hNames d L' hAct'.2.2) hAct'.2.2 hTrace hInner hClose hWidth hTape hFrame (hMachine.openToken seen cap) (hOpenStates seen cap) hp
 have hFalse:hit=false:=by
   cases h:hit
   · rfl
   · exact False.elim (hMiss (hh.mp h))
 have hBound:=le_trans A C _ _ _ hrow hPayM
 refine ⟨r',ip,le_trans A C _ _ _ hlo hrowlo,hBound,?_,by simpa only [hFalse,Bool.false_eq_true,if_false] using hf⟩
 intro t hL hH
 have hT:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ hH) (le_trans A C _ _ _ hBound hBudget)
 apply coveredNoExit3554 A P raw q b states h22 hLive hNo _ T t W F hTrace hT
 by_cases hearly:ltP A t r
 · exact hCover t hL hearly
 · exact hCover' t (not_lt_le A C _ _ hearly) hH
#print axioms firstMissCovered3570
end ATG.PAResearch.L3554



namespace ATG.PAResearch.L3482
open ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem rejectRewindRange3570(raw:List Bool)(q b s dst:Nat)(hs:s<q)
    (len n T start origin W F ip t:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b s a tr s tr 0 1)
    (hEnd:leP A (A.add start len) T)(hLen:leP A len T)(hip:leP A ip (sc M n))(hLo:leP A start t)(hHi:leP A t (A.add start len))
    (hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip len):
    (M).bit (stateAtI M (num M q) (num M b) n T t (num M s)) W:=by
  obtain ⟨k,hk⟩:=hLo
  subst t
  obtain ⟨d,hd⟩:=hHi
  rw [add_assoc A C] at hd
  have hK:leP A k len:=⟨d,add_cancel_left A C _ _ _ hd⟩
  obtain ⟨p,hp,hFrame⟩:=rejectRewindAll3482 A P raw q b s dst hs len n T start origin W F ip k
    hTrace hTable hEnd hLen hip hK hPayload hBase
  exact hFrame.1
#print axioms rejectRewindRange3570
end ATG.PAResearch.L3482



namespace ATG.PAResearch.L3490
open ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458
open ATG.PAResearch.L3554 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
noncomputable local instance shortCovDecEq3570 : DecidableEq A.α := Classical.decEq _

include P in
theorem shortLiteralCovered3570(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke s1 s2 sg rew:Nat)
 (n T origin i ip W F w width v:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hPrelude:StdSignPrelude3442 raw q b inside sign1 sign2 first f1 f2 stroke sg)
 (hs1:s1<q)(hs2:s2<q)(hrew:rew<q)(h22:22<q)
 (hStroke:StdStrokeRepeat3434 raw q b stroke s1 s2)
 (hReject:∀x:Nat,x=1∨x=2→StdToken3442 raw q b stroke s1 s2 rew 2 1 x 2 0 1)
 (hRew:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b rew a tr rew tr 0 1)
 (hExit:∀a:Nat,a≤3→StdVerifyRow3410 raw q b rew a 2 22 2 2 1)
 (hV:leP A width v)(hWidth:leP A (sc M width) T)
 (hRawSign:RawToken3442 A P n F ip 1 2 (if sg=1 then 1 else 2))
 (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
 (hRawStroke:RawStrokeRun3434 A P n (next3_3442 A P (next3_3442 A P ip)) F v)
 (hRawStop:RawToken3442 A P n F (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) width) 2 1 (if width=v then 2 else 1))
 (hTape:WitnessTape3434 A P (N q) (N b) n T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) n T origin i W (N inside) ip A.zero)
 (hBudget:ltP A (A.add (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) width)) width) T):
 (∀t,leP A i t→ltP A t (sc M (A.add (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) width)) width))→
    StateIn3514 A P (N q) (N b) n T t W [inside,sign1,sign2,first,f1,f2,stroke,s1,s2,rew])∧
 EchoFrame3426 A P (N q) (N b) n T origin
   (sc M (A.add (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) width)) width)) W
   (N 22) (sc M (sc M (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) width))) (M).one:=by
 let start:=next3_3442 A P (next3_3442 A P i)
 let qip:=next3_3442 A P (next3_3442 A P ip)
 let er:=tripleAt3434 A P start width
 let ei:=tripleAt3434 A P qip width
 have hEndB:leP A er T:=le_trans A C _ _ _ (next3Le3442 A P er)
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hBudget))
 have hStart:leP A start er:=add_ge_left A _ _
 have hTime:ltP A (sc M (sc M (next3_3442 A P i))) T:=
   lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hEndB)
 obtain ⟨hSignCover,hPreludeFrame⟩:=signPreludeCovered3554 A P raw q b inside sign1 sign2 first f1 f2 stroke sg n T origin i ip W F
   hTrace hPrelude hTime hRawSign hRawFirst hTape.1 hBase
 have hInput:leP A ei (sc M n):=le_trans A C _ _ _ (scLe3442 A P ei)
   (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hRawStop.1))
 have hHead(k:A.α):A.add (M).one k=sc M k:=by
   rw [add_comm A C];rfl
 have hHeadB:leP A (A.add (M).one width) T:=by rw [hHead];exact hWidth
 have hPayload(j:A.α)(hj:ltP A j width):∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (N q) (N b) n T origin (N 2) (sc M j)) (N tr):=by
   obtain ⟨tr,htr,hread,_⟩:=witnessRead3434 A P (N q) (N b) n T origin W w width j hTape hj
   exact ⟨tr,htr,hread⟩
 have hPayload'(j:A.α)(hj:ltP A j width):∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (N q) (N b) n T origin (N 2) (A.add (M).one j)) (N tr):=by
   rw [hHead];exact hPayload j hj
 have hStrokeFrame:=strokeAll3434 A P raw q b stroke s1 s2 hPrelude.strokeLive hs1 hs2 width n T start origin W F qip (M).one width
   hTrace hStroke (le_refl A C _) hEndB hInput hHeadB (fun k hk=>hRawStroke k (lt_le_trans A C _ _ _ hk hV)) hPayload' hPreludeFrame
 change EchoFrame3426 A P (N q) (N b) n T origin er W (N stroke) ei (A.add (M).one width) at hStrokeFrame
 rw [hHead] at hStrokeFrame
 have hStopTime:ltP A (sc M (sc M er)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P er)
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hBudget))
 obtain ⟨hh,ha0,ha1,ha2⟩:=hRawStop
 have hX:(if width=v then 2 else 1:Nat)=1∨(if width=v then 2 else 1:Nat)=2:=by split <;> simp
 have hRejectFrame:=tokenThreeCovered3546 A P raw q b stroke s1 s2 rew 2 1 (if width=v then 2 else 1) 2 0 1
   hPrelude.strokeLive hs1 hs2 (by omega) n T origin er ei (sc M (sc M ei)) (sc M width) width W F
   hTrace hStopTime hWidth hh ha0 ha1 ha2 hTape.2.1 hStrokeFrame (hReject _ hX)
   (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 have hFinal:=rejectRewindExit3482 A P raw q b rew 22 hrew (by omega) width n T (next3_3442 A P er) origin W F (sc M (sc M ei))
   hTrace hRew hExit hBudget (le_trans A C _ _ _ (scLe3442 A P _) hWidth) (lt_le A _ _ hh) hPayload hTape.1 hRejectFrame.2.2.2
 refine ⟨?_,hFinal⟩
 intro t hlo hhi
 by_cases h1:ltP A t start
 · have hSt:=hSignCover t hlo h1
   apply stateSubset3554 A P _ _ _ _ _ _ [inside,sign1,sign2,first,f1,f2] _ _ hSt
   intro u hu
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
   rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
 by_cases h2:ltP A t er
 · have hSt:=strokeRange3546 A P raw q b stroke s1 s2 hPrelude.strokeLive hs1 hs2 width n T start origin W F qip (M).one t
      hTrace hStroke (not_lt_le A C _ _ h1) h2 hEndB hInput hHeadB
      (fun k hk=>hRawStroke k (lt_le_trans A C _ _ _ hk hV)) hPayload' hPreludeFrame
   apply stateSubset3554 A P _ _ _ _ _ _ [stroke,s1,s2] _ _ hSt
   intro u hu
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
   rcases hu with rfl|rfl|rfl <;> simp
 by_cases h3:ltP A t (next3_3442 A P er)
 · rcases threePositions3554 A P er t (not_lt_le A C _ _ h2) h3 with he|he|he
   · exact ⟨stroke,by simp,he.symm ▸ hRejectFrame.1⟩
   · exact ⟨s1,by simp,he.symm ▸ hRejectFrame.2.1⟩
   · exact ⟨s2,by simp,he.symm ▸ hRejectFrame.2.2.1⟩
 have hT:leP A t (A.add (next3_3442 A P er) width):=by
   rw [scEq3005 A P] at hhi
   exact (lt_succ_le A C _ _).mp hhi
 exact ⟨rew,by simp,rejectRewindRange3570 A P raw q b rew 22 hrew width n T (next3_3442 A P er) origin W F (sc M (sc M ei)) t
   hTrace hRew (lt_le A _ _ hBudget) (le_trans A C _ _ _ (scLe3442 A P _) hWidth) (lt_le A _ _ hh)
   (not_lt_le A C _ _ h3) hT hPayload hRejectFrame.2.2.2⟩
#print axioms shortLiteralCovered3570
end ATG.PAResearch.L3490



namespace ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Execute exactly the good preceding literals, not the later out-of-range
-- suffix; the beta source roster only describes grammar, not states.
include P in
theorem partialLiteralCovered3570(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(initialCap:Bool)(states:List Nat)
 (g:GrammarRoster3458 A)(F m start L sourceWidth w width T origin i W K:A.α)
 (hRoster:GrammarRosterGood3458 A P g F m start L sourceWidth)
 (hK:leP A K g.count)(hRange:∀k,ltP A k K→ltP A (name3458 A P g k) width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:CoveredClauseMachine3554 raw q b inside states)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (inside false initialCap)) (tokenIp3458 A P (A.succ start)) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 4) L)) T):
 ∃hit cap:Bool,
 (∀t,leP A i t→ltP A t (A.add i (A.mul (N 4) (offset3458 A P g K)))→StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W states)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin
   (A.add i (A.mul (N 4) (offset3458 A P g K))) W (N (inside hit cap))
   (tokenIp3458 A P (A.add start (A.succ (offset3458 A P g K)))) A.zero:=by
 obtain ⟨plan,hCount,hr0,hip0,hNames,hPol,hRows,hIps,hSchedule⟩:=partialSchedule3482 A P g F m start L sourceWidth width i T K hRoster hK hRange hBudget
 have hBase':EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin (row3450 A P plan A.zero) W (N (inside false initialCap)) (ip3450 A P plan A.zero) A.zero:=by
   rw [hr0,hip0];exact hBase
 obtain ⟨hit,cap,_,_,hf⟩:=generatedClauseAll3450 A P raw q b inside initialCap plan (A.mul (N 3) m) T origin W F w width hTrace (coveredMachineBase3554 raw q b inside states hMachine) hSchedule hWidth hTape hBase'
   K (by rw [hCount];exact le_refl A C _)
 rw [hRows _ (le_refl A C _),hIps _ (le_refl A C _)] at hf
 refine ⟨hit,cap,?_,hf⟩
 intro t hlo hhi
 have hh:ltP A t (row3450 A P plan plan.count):=by
   rw [hCount,hRows _ (le_refl A C _)]
   exact hhi
 exact clauseScheduledCoverage3554 A P raw q b inside initialCap states plan (A.mul (N 3) m) T origin W F w width t
   hTrace hMachine hSchedule hWidth hTape hBase' (hr0.symm ▸ hlo) hh


#print axioms partialLiteralCovered3570
end ATG.PAResearch.L3482



namespace ATG.PAResearch.L3490
open ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
noncomputable local instance shortClauseCovDecEq3570 : DecidableEq A.α := Classical.decEq _

-- Exact fixed exterior row family for the too-short candidate path.
def ShortMachineCovered3570(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(states:List Nat):Prop:=
 ∀hit cap pos:Bool,∃sign1 sign2 first f1 f2 stroke s1 s2 rew:Nat,
 StdSignPrelude3442 raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke (if pos then 1 else 0)∧
 s1<q∧s2<q∧rew<q∧
 StdStrokeRepeat3434 raw q b stroke s1 s2∧
 (∀x:Nat,x=1∨x=2→StdToken3442 raw q b stroke s1 s2 rew 2 1 x 2 0 1)∧
 (∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b rew a tr rew tr 0 1)∧
 (∀a:Nat,a≤3→StdVerifyRow3410 raw q b rew a 2 22 2 2 1)∧
 (∀s∈[inside hit cap,sign1,sign2,first,f1,f2,stroke,s1,s2,rew],s∈states)

include P in
theorem shortClauseCovered3570(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(initialCap:Bool)(states:List Nat)
 (g:GrammarRoster3458 A)(F m start L sourceWidth w width T origin i W K:A.α)
 (hRoster:GrammarRosterGood3458 A P g F m start L sourceWidth)
 (hK:ltP A K g.count)(hRange:∀k,ltP A k K→ltP A (name3458 A P g k) width)
 (hBad:leP A width (name3458 A P g K))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:CoveredClauseMachine3554 raw q b inside states)(hShort:ShortMachineCovered3570 raw q b inside states)(h22:22<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (inside false initialCap)) (tokenIp3458 A P (A.succ start)) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 4) L)) T):
 ∃r ip,leP A i r∧leP A r (A.add i (A.mul (N 4) L))∧
 (∀t,leP A i t→ltP A t r→StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W states)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 22) ip (M).one:=by
 classical
 let d:=offset3458 A P g K
 let v:=name3458 A P g K
 let pol:=pol3458 A P g K
 let pos:Bool:=if pol=(M).one then true else false
 let r:=A.add i (A.mul (N 4) d)
 let ip:=tokenIp3458 A P (A.add start (A.succ d))
 obtain ⟨hit,cap,hPreCover,hFrame⟩:=partialLiteralCovered3570 A P raw q b inside initialCap states g F m start L sourceWidth w width T origin i W K
   hRoster (lt_le A _ _ hK) hRange hTrace hMachine hWidth hTape hBase hBudget
 obtain ⟨sign1,sign2,first,f1,f2,stroke,s1,s2,rew,hPrelude,hs1,hs2,hrew,hStroke,hReject,hRew,hExit,hStates⟩:=hShort hit cap pos
 obtain ⟨hSign,hFirst,hSt,hEnd⟩:=literalRaw3458 A P F m start L (A.succ d) v pol (hRoster.literals K hK)
 have hSign':RawToken3442 A P (A.mul (N 3) m) F ip 1 2 (if (if pos then 1 else 0:Nat)=1 then 1 else 2):=by
   by_cases hp:pol=(M).one <;> simp [pos,hp,ip] at hSign ⊢ <;> exact hSign
 have hStop:=shortStopRaw3490 A P F m start L (A.succ d) v pol width (hRoster.literals K hK) hBad
 have hPay:=shortPrefixBudget3482 A P g F m start L sourceWidth i width K T hRoster hK hBad hBudget
 obtain ⟨hShortCover,hf⟩:=shortLiteralCovered3570 A P raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke s1 s2 (if pos then 1 else 0) rew
   (A.mul (N 3) m) T origin r ip W F w width v hTrace hPrelude hs1 hs2 hrew h22 hStroke hReject hRew hExit hBad hWidth hSign' hFirst hSt hStop hTape hFrame hPay
 refine ⟨_,_,?_,?_,?_,hf⟩
 · rw [shortCost3482 A P]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
 · rw [shortCost3482 A P]
   have hcost:leP A (A.add (A.mul (N 4) width) (N 10)) (A.mul (N 4) (A.add v (N 3))):=by
     rw [mul_add A C,←numMul3458 A P]
     have h10:leP A (N 10) (N 12):=numMono2965 A P 10 12 (by decide)
     apply le_trans A C _ _ _ (add_mono_left A C _ _ (A.mul (N 4) width) h10)
     rw [add_comm A C (A.mul (N 4) width) (N 12),add_comm A C (A.mul (N 4) v) (N 12)]
     exact add_mono_left A C _ _ _ (mul_mono_left A C _ _ (N 4) hBad)
   apply le_trans A C _ _ _ (add_mono_left A C _ _ r hcost)
   unfold r d v
   rw [add_assoc A C,←mul_add A C,←hRoster.advances K hK]
   exact add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 4) (hRoster.bounded _ ((succ_le_lt A C _ _).mpr hK)))
  
 · intro t hlo hhi
   by_cases ht:ltP A t r
   · exact hPreCover t hlo ht
   · obtain ⟨s,hs,hbit⟩:=hShortCover t (not_lt_le A C _ _ ht) hhi
     exact ⟨s,hStates s hs,hbit⟩

#print axioms shortClauseCovered3570
end ATG.PAResearch.L3490




namespace ATG.PAResearch.L3490
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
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
theorem openingShortCovered3570(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(seen cap:Bool)(states:List Nat)
 (F m t L w width T origin i W:A.α)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L))
 (hWide:HugeLiteral3490 A P F m t L width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)(hInner:CoveredClauseMachine3554 raw q b inside states)
 (hShort:ShortMachineCovered3570 raw q b inside states)(hOpenStates:outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)(h22:22<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside seen cap)) (tokenIp3458 A P t) A.zero)
 (hBudget:leP A (next3_3442 A P (A.add (next3_3442 A P i) (A.mul (N 4) L))) T):
 ∃r ip,leP A i r∧leP A r (A.add i (A.add (A.mul (N 4) L) (N 6)))∧
 (∀j,leP A i j→ltP A j r→StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T j W states)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 22) ip (M).one:=by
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
 obtain ⟨hp,hb0,hb1,hb2⟩:=hRaw
 have hFrame:=tokenThreeCovered3546 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap) (inside false cap)
   1 1 1 2 1 2 (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
   (A.mul (N 3) m) T origin i (tokenIp3458 A P t) (sc M (sc M (sc M (tokenIp3458 A P t)))) A.zero A.zero W F
   hTrace hTime (zero_le A C _) hp hb0 hb1 hb2 hTape.1 hBase (hMachine.openToken seen cap)
   (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P _ _ hp)
 have hFrame':EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i3 W (N (inside false cap))
   (tokenIp3458 A P (A.succ t)) A.zero:=by
   rw [tokenIpNext3458 A P];exact hFrame.2.2.2
 obtain ⟨g,hg,K,hK,hBad,hRange⟩:=firstWide3490 A P F m t L width hGrammar hWide
 obtain ⟨r,ip,hlo,hr,hCover,hf⟩:=shortClauseCovered3570 A P raw q b inside cap states g F m t L L w width T origin i3 W K
   hg hK hRange hBad hTrace hInner hShort h22 hWidth hTape hFrame' hT0
 have hBound:leP A r (next3_3442 A P T0):=le_trans A C _ _ _ hr (next3Le3442 A P T0)
 have hEq:next3_3442 A P T0=A.add i (A.add (A.mul (N 4) L) (N 6)):=clausePayEq3474 A P i L
 refine ⟨r,ip,le_trans A C _ _ _ (next3Le3442 A P i) hlo,hEq ▸ hBound,?_,hf⟩
 intro j hlo' hhi'
 by_cases ht:ltP A j i3
 · rcases threePositions3554 A P i j hlo' ht with he|he|he
   · exact ⟨outside seen cap,hOpenStates.1,he.symm ▸ hFrame.1⟩
   · exact ⟨hMachine.open1 seen cap,hOpenStates.2.1,he.symm ▸ hFrame.2.1⟩
   · exact ⟨hMachine.open2 seen cap,hOpenStates.2.2,he.symm ▸ hFrame.2.2.1⟩
 · exact hCover j (not_lt_le A C _ _ ht) hhi'
#print axioms openingShortCovered3570
end ATG.PAResearch.L3490




namespace ATG.PAResearch.L3490
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem unsafeCovered3570(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T origin i W:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
    (¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w)∨HugeLiteral3490 A P F m t L width))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)(hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)(hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)(h22:22<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 ∃r ip,leP A i r∧leP A r (A.add i (A.mul (N 10) m))∧
 (∀t,leP A i t→ltP A t r→StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W states)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 22) ip (M).one:=by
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
 obtain ⟨r,hlo,hr,hCover,seen,cap,_,_,hFrame⟩:=outerPrefixCovered3554 A P raw q b inside outside states F m w width T origin i W
   count a z k h0 hedges (lt_le A _ _ hkc) hNames hHit hTrace hMachine hInner hClose hOpenStates hWidth hTape hBase hBudget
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
 · obtain ⟨r',ip,hlo',hr',hCover',hf⟩:=openingShortCovered3570 A P raw q b inside outside seen cap states F m d L' w width T origin r W
     hAct'.2.2 hWide hTrace hMachine hInner hShort (hOpenStates seen cap) h22 hWidth hTape hFrame hp
   refine ⟨r',ip,le_trans A C _ _ _ hlo hlo',le_trans A C _ _ _ hr' hPayM,?_,hf⟩
   intro t hL hH
   by_cases hh:ltP A t r
   · exact hCover t hL hh
   · exact hCover' t (not_lt_le A C _ _ hh) hH
 · have hMiss:=hUnsafe.resolve_right hWide
   have hRange(j'' a' p:A.α)(hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) d L') j'' a' p):ltP A a' width:=by
     by_contra hn;exact hWide ⟨j'',a',p,hl,not_lt_le A C _ _ hn⟩
   obtain ⟨r',ip,hit,cap',hh,_,hrowlo,hrow,_,hCover',hf⟩:=actualClauseCovered3554 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap states (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L' w width T origin r W hRange hAct'.2.2 hTrace hInner hClose hWidth hTape hFrame (hMachine.openToken seen cap) (hOpenStates seen cap) hp
   have hFalse:hit=false:=by
     cases h:hit
     · rfl
     · exact False.elim (hMiss (hh.mp h))
   refine ⟨r',ip,le_trans A C _ _ _ hlo hrowlo,le_trans A C _ _ _ hrow hPayM,?_,by simpa only [hFalse,Bool.false_eq_true,if_false] using hf⟩
   intro t hL hH
   by_cases hh:ltP A t r
   · exact hCover t hL hh
   · exact hCover' t (not_lt_le A C _ _ hh) hH

#print axioms unsafeCovered3570
end ATG.PAResearch.L3490

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem legalFirstCandidate3570(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T origin i W:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h22:22<q)(hLive:∀s∈states,s<q)(hNo:22∉states)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 ∃r ip,∃yes:Bool,leP A i r∧leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W [22,q])∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if yes then q else 22)) ip
  (if yes then A.zero else (M).one):=by
 classical
 by_cases hNames:WidthBound3482 A P F m width
 · have hVal:=valInRange3482 A P F m w width hF hFM hGrammar hW hWM hNames
   by_cases hHit:AllHit3482 A P F m w
   · obtain ⟨r,cap,hlo,hr,hcap,hCover,hf⟩:=allHitFirstMarker3570 A P raw q b inside outside states F m w width T origin i W hNon
       hGrammar hNames hHit hTrace hMachine hInner hClose hOpenStates hWidth hTape hBase hBudget h22 hLive hNo hFinal
     exact ⟨r,tokenIp3458 A P m,cap,hlo,hr,hcap.trans (⟨fun h=>hVal.mpr ⟨hHit,h⟩,fun h=>(hVal.mp h).2⟩),hCover,hf⟩
   · have hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
       ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w):=by
       by_contra hn;apply hHit;intro t L hg;by_contra hm;exact hn ⟨t,L,hg,hm⟩
     have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
     obtain ⟨r,ip,hlo,hr,hCover,hf⟩:=firstMissCovered3570 A P raw q b inside outside states F m w width T origin i W
       hGrammar hNames hBad hTrace hMachine hInner hClose hOpenStates hWidth hTape hBase hB h22 hLive hNo
     refine ⟨r,ip,false,hlo,le_trans A C _ _ _ hr (lt_le A _ _ (lt_self_succ A C _)),?_,hCover,by simpa using hf⟩
     constructor
     · intro h;cases h
     · intro h;exact False.elim (hHit (hVal.mp h).1)
 · have hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧HugeLiteral3490 A P F m t L width:=by
     by_contra hn;apply hNames;intro t L hg j a p hl
     by_contra hh;exact hn ⟨t,L,hg,j,a,p,hl,not_lt_le A C _ _ hh⟩
   obtain ⟨t,L,hg,hw⟩:=hBad
   have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
   obtain ⟨r,ip,hlo,hr,hCover,hf⟩:=unsafeCovered3570 A P raw q b inside outside states F m w width T origin i W hGrammar
     ⟨t,L,hg,Or.inr hw⟩ hTrace hMachine hInner hClose hShort hOpenStates h22 hWidth hTape hBase hB
   refine ⟨r,ip,false,hlo,le_trans A C _ _ _ hr (lt_le A _ _ (lt_self_succ A C _)),?_,?_,by simpa using hf⟩
   · constructor
     · intro h;cases h
     · intro h;exact False.elim (hNames (validRange3490 A P F m w width hW h))
   · intro t hL hH
     have hT:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ hH) (le_trans A C _ _ _ hr hB)
     exact coveredNoExit3554 A P raw q b states h22 hLive hNo _ T t W F hTrace hT (hCover t hL hH)
#print axioms legalFirstCandidate3570
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3514 ATG.PAResearch.L3530 ATG.PAResearch.L3538
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem rejectOrdinalAdvance3570(raw:List Bool)(q b:Nat)(hq:35<q)
 (n T start ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (sc M (sc M (A.add start width))) T)
 (hWidth:leP A width n)(hMeasureBound:leP A (sc M n) T)(hip:leP A ip (sc M n))
 (hCandidate:Candidate3498 A P x width)
 (hBase:CarryFrame3506 A P (N q) (N b) n T start W x width A.zero ip)
 (hWH:(M).bit (headAtI M (N q) (N b) n T start (N 3) width) W)
 (hBlank:BlankTail3514 A P (N q) (N b) n T start W width)
 (hMeasured:Measured3394 A P (N q) (N b) n T start n W)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hNo:StdStatusNo3514 raw q b):
 (∃r width',leP A start r∧leP A r (sc M (sc M (sc M (A.add start width))))∧
   leP A width' n∧Candidate3498 A P (A.succ x) width'∧
   (M).bit (stateAtI M (N q) (N b) n T r (N 8)) W∧
   (M).bit (inputAtI M (N q) (N b) n T r ip) W∧
   (M).bit (headAtI M (N q) (N b) n T r (N 2) (sc M width')) W∧
   WitnessTape3434 A P (N q) (N b) n T r W (A.succ x) width'∧
   (M).bit (headAtI M (N q) (N b) n T r (N 3) width') W∧
   Measured3394 A P (N q) (N b) n T r n W∧BlankTail3514 A P (N q) (N b) n T r W width')∨
 (ExhaustWidth3498 A P x width n∧
  (M).bit (stateAtI M (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) (N (q+1))) W):=by
 have hw:leP A (sc M width) T:=by
   obtain ⟨d,hd⟩:=hWidth
   apply le_trans A C _ _ _ _ hMeasureBound
   rw [scEq3005 A P width,scEq3005 A P n]
   exact ⟨d,by rw [succ_add A C,hd]⟩
 have hEnd0:ltP A (A.add start width) T:=
   lt_le_trans A C _ _ _ (scLt3442 A P _) (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hEnd))
 rcases candidateAdvance3498 A P x width n hCandidate hWidth with hc|hg|he
 · obtain ⟨hS,hI,hH,hW,hWH',hM,hB⟩:=sameWidthFull3530 A P raw q b (by omega) n T start ip W F x width
     hTrace hEnd0 hw hip hBase hc hWH hBlank hMeasured hMeasureBound hOne hZero hRight hE1 hE0 hER
   exact Or.inl ⟨sc M (A.add start width),width,
     le_trans A C _ _ _ (add_ge_left A _ _) (scLe3442 A P _),
     le_trans A C _ _ _ (scLe3442 A P _) (scLe3442 A P _),
     hWidth,hc.1,hS,hI,hH,hW,hWH',hM,hB⟩
 · have hw':leP A (A.succ width) n:=(succ_le_lt A C _ _).mpr hg.1
   have hwT:leP A (sc M (A.succ width)) T:=by
     obtain ⟨d,hd⟩:=hw'
     apply le_trans A C _ _ _ _ hMeasureBound
     rw [scEq3005 A P (A.succ width),scEq3005 A P n]
     exact ⟨d,by rw [succ_add A C,hd]⟩
   obtain ⟨hS,hI,hH,hW,hWH',hM,hB⟩:=growWidthFull3538 A P raw q b hq n T start ip W F x width
     hTrace hEnd hwT hip hBase hg hWH hBlank hMeasured hMeasureBound hOne hE1 hWidthTable hOverflow hGrow hE28 hE35
   have hWH'':(M).bit (headAtI M (N q) (N b) n T (sc M (sc M (sc M (A.add start width)))) (N 3) (A.succ width)) W:=by
     rw [←scEq3005 A P width];exact hWH'
   exact Or.inl ⟨sc M (sc M (sc M (A.add start width))),A.succ width,
      le_trans A C _ _ _ (add_ge_left A _ _) (next3Le3442 A P _),le_refl A C _,hw',hg.2.2.2.1,hS,hI,hH,hW,hWH'',hM,hB⟩
 · have hEq:width=n:=he.1
   subst width
   exact Or.inr ⟨he,fullExhaust3514 A P raw q b (by omega) n T start ip W F x hTrace hEnd hMeasureBound hip he.2.1 hBase hWH hMeasured
     hOne hE1 hWidthTable hOverflow hFlag hNo⟩
#print axioms rejectOrdinalAdvance3570
end ATG.PAResearch.L3554
