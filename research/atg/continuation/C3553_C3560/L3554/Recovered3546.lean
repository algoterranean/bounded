import FirstExit3538
import OrderedSlots3546
import OuterPrefixRange3490
namespace ATG.PAResearch.L3546
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3490
open ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3269 ATG.PAResearch.L3370
open Arithmetic (feval beta teval)
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
def tripleCrossD3546:DFormula := dlt (.var 2) (.add (.var 1) (.mul (nTerm3101 3) (.var 0)))
def tripleCrossEnv3546(A:Arithmetic.{0})(start t:A.α):A.Env := fun i => if i=0 then start else t
theorem tripleCrossExact3546(start t k:A.α):
  feval E (Arithmetic.push k (tripleCrossEnv3546 A start t)) tripleCrossD3546 ↔ ltP A t (tripleAt3434 A P start k) := by
  unfold tripleCrossD3546
  rw [Arithmetic.dlt_eval E H]
  unfold tripleAt3434
  simp only [Arithmetic.teval,nTermEval3101 A P]
  rfl
include P in
theorem tripleCross3546(start t K:A.α)(hLo:leP A start t)(hHi:ltP A t (tripleAt3434 A P start K)):
  ∃j,ltP A j K∧(t=tripleAt3434 A P start j∨t=sc M (tripleAt3434 A P start j)∨t=sc M (sc M (tripleAt3434 A P start j))) := by
  obtain ⟨k,hK,hk,hpre⟩:=leastFormula3490 A P tripleCrossD3546 (tripleCrossEnv3546 A start t) K ((tripleCrossExact3546 A P start t K).mpr hHi)
  have ht:ltP A t (tripleAt3434 A P start k):=(tripleCrossExact3546 A P start t k).mp hk
  have hn:k≠A.zero:=by intro h;rw [h,tripleZero3434 A P] at ht;exact lt_not_le A C _ _ ht hLo
  have hp:ltP A A.zero k:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hn⟩
  obtain ⟨j,hj⟩:=hp
  rw [zero_add A C] at hj
  subst k
  have hL:leP A (tripleAt3434 A P start j) t:=not_lt_le A C _ _ (fun h=>hpre j (lt_self_succ A C _) ((tripleCrossExact3546 A P start t j).mpr h))
  have hJ:ltP A j K:=(succ_le_lt A C _ _).mp hK
  rw [tripleSucc3434 A P] at ht
  rw [scEq3005 A P (sc M (sc M (tripleAt3434 A P start j)))] at ht
  rcases (lt_succ_cases A C _ _).mp ht with hlt|he
  · rw [scEq3005 A P (sc M (tripleAt3434 A P start j))] at hlt
    rcases (lt_succ_cases A C _ _).mp hlt with hlt'|he'
    · rw [scEq3005 A P (tripleAt3434 A P start j)] at hlt'
      rcases (lt_succ_cases A C _ _).mp hlt' with hn|he''
      · exact False.elim (lt_not_le A C _ _ hn hL)
      · exact ⟨j,hJ,Or.inl he''⟩
    · exact ⟨j,hJ,Or.inr (Or.inl he')⟩
  · exact ⟨j,hJ,Or.inr (Or.inr he)⟩
#print axioms tripleCrossExact3546
#print axioms tripleCross3546
end ATG.PAResearch.L3546



namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
open ATG.PAResearch.L3546 ATG.PAResearch.L3514
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem strokeRange3546(raw:List Bool)(q b s s1 s2:Nat)
    (hs:s<q)(hs1:s1<q)(hs2:s2<q)
    (L n T start origin W F ip h t:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdStrokeRepeat3434 raw q b s s1 s2)(hLo:leP A start t)(hHi:ltP A t (tripleAt3434 A P start L))
    (hEnd:leP A (tripleAt3434 A P start L) T)
    (hInputEnd:leP A (tripleAt3434 A P ip L) (sc M n))(hHeadEnd:leP A (A.add h L) T)
    (hRaw:RawStrokeRun3434 A P n ip F L)
    (hPayload:∀j,ltP A j L→∃tr:Nat,tr≤1∧pairAtI M W
       (cellAtI M (num M q) (num M b) n T origin J (A.add h j)) (num M tr))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip h):
    StateIn3514 A P (num M q) (num M b) n T t W [s,s1,s2]:=by
  obtain ⟨k,hk,hAt⟩:=tripleCross3546 A P start t L hLo hHi
  have hPrev:=strokeAll3434 A P raw q b s s1 s2 hs hs1 hs2 L n T start origin W F ip h k hTrace hTable
    (lt_le A _ _ hk) hEnd hInputEnd hHeadEnd hRaw hPayload hBase
  obtain ⟨h0,h1,h2⟩:=strokeCovered3546 A P raw q b s s1 s2 hs hs1 hs2 k L n T start origin W F ip h
    hTrace hTable hk hEnd hInputEnd hHeadEnd hRaw hPayload hPrev
  rcases hAt with he|he|he
  · exact ⟨s,by simp,he.symm ▸ h0⟩
  · exact ⟨s1,by simp,he.symm ▸ h1⟩
  · exact ⟨s2,by simp,he.symm ▸ h2⟩

#print axioms strokeRange3546
end ATG.PAResearch.L3434



namespace ATG.PAResearch.L3434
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
theorem rewindRange3546(raw:List Bool)(q b s dst:Nat)(hs:s<q)
    (len n T start origin W F ip t:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdRew3434 raw q b s dst)
    (hEnd:leP A (A.add start len) T)(hLen:leP A len T)(hip:leP A ip (sc M n))(hLo:leP A start t)(hHi:leP A t (A.add start len))
    (hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip len):
    (M).bit (stateAtI M (num M q) (num M b) n T t (num M s)) W:=by
  obtain ⟨k,hk⟩:=hLo
  subst t
  obtain ⟨d,hd⟩:=hHi
  rw [add_assoc A C] at hd
  have hK:leP A k len:=⟨d,add_cancel_left A C _ _ _ hd⟩
  obtain ⟨p,hp,hFrame⟩:=rewindAll3434 A P raw q b s dst hs len n T start origin W F ip k
    hTrace hTable hEnd hLen hip hK hPayload hBase
  exact hFrame.1

#print axioms rewindRange3546
end ATG.PAResearch.L3434



namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3426 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def outerOrderedD3546(outside:Bool→Bool→Nat):DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
   (.ex (dand (dle (.var 12) (.var 0)) (dand (dle (.var 0) (.add (.var 12) (.mul (nTerm3101 10) (.var 1))))
     (boolCases3450 (fun seen=>boolCases3450 (fun cap=>outerFrameFlags3474 outside seen cap))))))))

def OuterOrderedFrame3546(outside:Bool→Bool→Nat)(k d q bits n T origin W i width F m:A.α):Prop:=
 ∃r:A.α,leP A i r∧leP A r (A.add i (A.mul (N 10) d))∧
 ∃seen cap:Bool,(seen=true↔k≠A.zero)∧(cap=true↔CapPrefix3474 A P F m d width)∧
   EchoFrame3426 A P q bits n T origin r W (N (outside seen cap)) (tokenIp3458 A P d) A.zero

theorem outerOrderedExact3546(outside:Bool→Bool→Nat)(k count a b q bits n T origin W i width F m:A.α):
 feval E (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m)) (outerOrderedD3546 outside)↔
 (leP A k count→OuterOrderedFrame3546 A P outside k (beta E a b k) q bits n T origin W i width F m):=by
 unfold outerOrderedD3546
 change (feval E _ (dle _ _)→∃d,feval E (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold OuterOrderedFrame3546
 constructor
 · rintro ⟨d,hd⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hd
   change d=beta E a b k∧(∃r,feval E _ (dand _ _)) at hd
   obtain ⟨rfl,r,hr⟩:=hd
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr
   obtain ⟨hlo,hr⟩:=hr
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr
   obtain ⟨hle,hh⟩:=hr
   rw [boolCasesExact3450 A P] at hh
   obtain ⟨seen,hs⟩:=hh
   rw [boolCasesExact3450 A P] at hs
   obtain ⟨cap,hcap⟩:=hs
   exact ⟨r,hlo,by simpa only [Arithmetic.teval,nTermEval3101 A P] using hle,seen,cap,(outerFlagsExact3474 A P outside seen cap r _ k count a b q bits n T origin W i width F m).mp hcap⟩
 · rintro ⟨r,hlo,hle,seen,cap,h⟩
   refine ⟨beta E a b k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
   refine ⟨rfl,r,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
   refine ⟨hlo,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,boolCasesExact3450 A P]
   refine ⟨by simpa only [Arithmetic.teval,nTermEval3101 A P] using hle,seen,?_⟩
   rw [boolCasesExact3450 A P]
   exact ⟨cap,(outerFlagsExact3474 A P outside seen cap r _ k count a b q bits n T origin W i width F m).mpr h⟩

#print axioms outerOrderedExact3546
end ATG.PAResearch.L3474


namespace ATG.PAResearch.L3490
open ATG.PAResearch.L3474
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
theorem outerPrefixOrdered3546(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (count a z K:A.α)
 (h0:beta E a z A.zero=A.zero)
 (hedges:∀j,ltP A j count→∃L,ActualClause3474 A P F m (beta E a z j) L∧beta E a z (A.succ j)=A.add (beta E a z j) L)
 (hK:leP A K count)
 (hNames:∀j L,ltP A j K→ActualClause3474 A P F m (beta E a z j) L→
    ∀j' a' p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) j' a' p→ltP A a' width)
 (hHit:∀j L,ltP A j K→ActualClause3474 A P F m (beta E a z j) L→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 OuterOrderedFrame3546 A P outside K (beta E a z K) (N q) (N b) (A.mul (N 3) m) T origin W i width F m:=by
 let n:=A.mul (N 3) m
 let ρ:=outerExecEnv3474 A K a z (N q) (N b) n T origin W i width F m
 have hb:feval E (Arithmetic.push A.zero ρ) (outerOrderedD3546 outside):=by
   apply (outerOrderedExact3546 A P outside _ K a z (N q) (N b) n T origin W i width F m).mpr
   intro _
   rw [h0]
   refine ⟨i,le_refl A C _,add_ge_left A _ _,false,false,?_,?_,hBase⟩
   · simp
   · constructor
     · intro h;cases h
     · rintro ⟨s,L,hs,_,_⟩;exact False.elim (not_lt_zero A C s hs)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (outerOrderedD3546 outside)):
   feval E (Arithmetic.push (A.succ k) ρ) (outerOrderedD3546 outside):=by
   apply (outerOrderedExact3546 A P outside _ K a z (N q) (N b) n T origin W i width F m).mpr
   intro hle
   have hlt:ltP A k K:=(succ_le_lt A C _ _).mp hle
   let d:=beta E a z k
   obtain ⟨r,hlo,hr,seen,cap,hSeen,hCap,hFrame⟩:=(outerOrderedExact3546 A P outside k K a z (N q) (N b) n T origin W i width F m).mp hk (lt_le A _ _ hlt)
   obtain ⟨L,hAct,hNext⟩:=hedges k (lt_le_trans A C _ _ _ hlt hK)
   have hPay:=outerBudget3474 A P i r d L hr hAct.1
   have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L))) T:=
     le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct.2.1)) hBudget
   have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L))) T:=by
     rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
   obtain ⟨r',ip,hit,cap',hh,hc,hrowlo,hrow,hip,hf⟩:=actualClauseOrdered3546 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L w width T origin r W (hNames k L hlt hAct) hAct.2.2 hTrace hMachine.clause hMachine.close hWidth hTape hFrame (hMachine.openToken seen cap) hp
   have hh':hit=true:=hh.mpr (hHit k L hlt hAct)
   have hCap':cap'=true↔CapPrefix3474 A P F m (A.add d L) width:=
     hc.trans ((or_congr hCap Iff.rfl).trans (capUpdate3474 A P F m d L width hAct).symm)
   rw [hNext]
   refine ⟨r',le_trans A C _ _ _ hlo hrowlo,le_trans A C _ _ _ hrow hPay,true,cap',?_,hCap',?_⟩
   · simp [(C).noZero k]
   · simp only [hh',if_true,hip hh'] at hf
     exact hf
 exact (outerOrderedExact3546 A P outside K K a z (N q) (N b) n T origin W i width F m).mp
   (expanded_induction A C (outerOrderedD3546 outside) ρ hb hs K) (le_refl A C _)

#print axioms outerPrefixOrdered3546
end ATG.PAResearch.L3490
