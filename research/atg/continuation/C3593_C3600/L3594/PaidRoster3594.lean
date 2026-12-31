import CapSyntax3586
import GuardedOrdinal3586
import SpentEnvelope3530
namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def Ready3594(q b n T row W x width ip fh total remain:A.α):Prop:=
 leP A row T∧leP A width n∧leP A ip (sc M n)∧leP A remain total∧Candidate3498 A P x width∧
 CapEcho3522 A P q b n T row row W (N 8) ip (sc M total)∧
 (M).bit (headAtI M q b n T row (N 2) (sc M width)) W∧
 (M).bit (headAtI M q b n T row (N 3) width) W∧
 FlagZero3530 A P q b n T row W fh∧
 CapTape3522 A P q b n T row W total remain∧
 WitnessTape3434 A P q b n T row W x width∧
 BlankTail3514 A P q b n T row W width∧
 Measured3394 A P q b n T row n W

-- Literal ready frame: free [q,b,n,T,row,W,x,width,ip,fh,total,remain].
def readyEnv3594(A:Arithmetic.{0})(q b n T row W x width ip fh total remain:A.α):A.Env:=
 fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else
   if j=4 then row else if j=5 then W else if j=6 then x else if j=7 then width else if j=8 then ip else
   if j=9 then fh else if j=10 then total else remain

def readyCapSub3594:TS:=fun j=>.var (if j<6 then j else if j=6 then 10 else 11)
def readyWidthSub3594:TS:=fun j=>.var (if j<7 then j else 7)
def readyMeasureSub3594:TS:=fun j=>.var (if j<7 then j else 2)

def readyFieldsD3594:DFormula:=dand
 (bitD (.var 5) (stateT3346 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (nTerm3101 8)))
 (dand (bitD (.var 5) (inputT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 8)))
  (dand (bitD (.var 5) (capHeadT3522 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 10))))
   (dand (bitD (.var 5) (candHeadT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 7))))
    (dand (bitD (.var 5) (headT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 7)))
      (dand (bitD (.var 5) (flagHeadT3530 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 9)))
       (zeroBitsD3586 (.var 5) (flagCellT3530 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 9))))))))

def readyTapesD3594:DFormula:=dand (substF readyCapSub3594 actualCapD3586)
 (dand (substF readyWidthSub3594 actualWitnessD3586)
  (dand (substF readyWidthSub3594 actualBlankD3586)
     (substF readyMeasureSub3594 actualMeasuredD3586)))

def readyD3594:DFormula:=dand (dle (.var 4) (.var 3))
 (dand (dle (.var 7) (.var 2)) (dand (dle (.var 8) (.succ (.var 2)))
  (dand (dle (.var 11) (.var 10)) (dand (lenD (.var 6) (.succ (.var 7)))
   (dand readyFieldsD3594 readyTapesD3594)))))

theorem readyCapEnv3594(q b n T row W x width ip fh total remain:A.α):
 Arithmetic.envT E (readyEnv3594 A q b n T row W x width ip fh total remain) readyCapSub3594=
 actualCapEnv3586 A q b n T row W total remain:=by
 funext j
 unfold Arithmetic.envT readyCapSub3594
 by_cases h:j<6
 · have hJ:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
 · by_cases he:j=6
   · subst j;rfl
   · simp only [if_neg h,if_neg he]
     have h7:7≤j:=by omega
     unfold actualCapEnv3586
     have h0:j≠0:=by omega
     have h1:j≠1:=by omega
     have h2:j≠2:=by omega
     have h3:j≠3:=by omega
     have h4:j≠4:=by omega
     have h5:j≠5:=by omega
     simp only [h0,h1,h2,h3,h4,h5,he,if_false]
     rfl

theorem readyWidthEnv3594(q b n T row W x width ip fh total remain:A.α):
 Arithmetic.envT E (readyEnv3594 A q b n T row W x width ip fh total remain) readyWidthSub3594=
 actualCapEnv3586 A q b n T row W x width:=by
 funext j
 unfold Arithmetic.envT readyWidthSub3594
 by_cases h:j<7
 · have hJ:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
 · simp only [if_neg h]
   unfold actualCapEnv3586
   have h0:j≠0:=by omega
   have h1:j≠1:=by omega
   have h2:j≠2:=by omega
   have h3:j≠3:=by omega
   have h4:j≠4:=by omega
   have h5:j≠5:=by omega
   have h6:j≠6:=by omega
   simp only [h0,h1,h2,h3,h4,h5,h6,if_false]
   rfl

theorem readyMeasureEnv3594(q b n T row W x width ip fh total remain:A.α):
 Arithmetic.envT E (readyEnv3594 A q b n T row W x width ip fh total remain) readyMeasureSub3594=
 actualCapEnv3586 A q b n T row W x n:=by
 funext j
 unfold Arithmetic.envT readyMeasureSub3594
 by_cases h:j<7
 · have hJ:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
 · simp only [if_neg h]
   unfold actualCapEnv3586
   have h0:j≠0:=by omega
   have h1:j≠1:=by omega
   have h2:j≠2:=by omega
   have h3:j≠3:=by omega
   have h4:j≠4:=by omega
   have h5:j≠5:=by omega
   have h6:j≠6:=by omega
   simp only [h0,h1,h2,h3,h4,h5,h6,if_false]
   rfl

theorem readyExact3594(q b n T row W x width ip fh total remain:A.α):
 feval E (readyEnv3594 A q b n T row W x width ip fh total remain) readyD3594↔
 Ready3594 A P q b n T row W x width ip fh total remain:=by
 unfold readyD3594 readyFieldsD3594 readyTapesD3594 Ready3594
 simp only [Arithmetic.dand_eval]
 rw [Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,
    lenD_graph E H Q (actualWordGraphs E H (expanded_beta A C) (expanded_induction A C) Q (expanded_length_laws A C)),
    bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,
    bitD_internal E H Q,capHeadExact3522 A P,bitD_internal E H Q,candHeadTExact3402 A P,
    bitD_internal E H Q,headTExact3386 A P,bitD_internal E H Q,flagHeadExact3530 A P,
    zeroBitsExact3586 A P,flagCellExact3530 A P]
 rw [Arithmetic.substF_eval,readyCapEnv3594 A P,actualCapExact3586 A P,
     Arithmetic.substF_eval,readyWidthEnv3594 A P,actualWitnessExact3586 A P,
     Arithmetic.substF_eval,readyWidthEnv3594 A P,actualBlankExact3586 A P,
     Arithmetic.substF_eval,readyMeasureEnv3594 A P,actualMeasuredExact3586 A P]
 simp only [Arithmetic.teval,readyEnv3594,nTermEval3101 A P,scEq3005 A P]
 unfold Candidate3498 CapEcho3522 FlagZero3530
 tauto
#print axioms readyCapEnv3594
#print axioms readyWidthEnv3594
#print axioms readyMeasureEnv3594
#print axioms readyExact3594
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem succMono3594(a b:A.α)(h:leP A a b):leP A (A.succ a) (A.succ b):=by
 obtain ⟨d,hd⟩:=h;exact ⟨d,by rw [succ_add A C,hd]⟩
include P in
theorem addMono3594(a b c d:A.α)(hab:leP A a b)(hcd:leP A c d):leP A (A.add a c) (A.add b d):=by
 have h1:leP A (A.add a c) (A.add b c):=by rw [add_comm A C a c,add_comm A C b c];exact add_mono_left A C _ _ _ hab
 exact le_trans A C _ _ _ h1 (add_mono_left A C _ _ _ hcd)

noncomputable def testBound3594(i L width ip m:A.α):A.α:=
 A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m))
noncomputable def stepBound3594(i L width ip m:A.α):A.α:=
 A.succ (A.succ (A.succ (A.add (testBound3594 A P i L width ip m) width)))
noncomputable def stepBudget3594(total n m:A.α):A.α:=
 stepBound3594 A P A.zero total n (A.succ n) m

include P in
theorem stepBoundShift3594(i L width ip m:A.α):
 stepBound3594 A P i L width ip m=A.add i (stepBound3594 A P A.zero L width ip m):=by
 unfold stepBound3594 testBound3594 testEntry3522
 rw [paidRowExact3530 A P,paidRowExact3530 A P,zero_add A C]
 simp only [←(C).addS,add_assoc A C]

include P in
theorem stepBoundMono3594(i L width ip m total n:A.α)
 (hL:leP A L total)(hW:leP A width n)(hi:leP A ip (A.succ n)):
 leP A (stepBound3594 A P i L width ip m) (A.add i (stepBudget3594 A P total n m)):=by
 rw [stepBoundShift3594 A P]
 apply add_mono_left A C
 unfold stepBudget3594 stepBound3594 testBound3594 testEntry3522 paidRow3530 pivotRow3530 seekRow3530
 repeat first | apply succMono3594 A P | apply addMono3594 A P | exact hL | exact hW | exact hi | exact le_refl A C _

include P in
theorem stepHorizon3594(i L width ip m total n T:A.α)
 (hL:leP A L total)(hW:leP A width n)(hi:leP A ip (sc M n))
 (hT:leP A (A.add i (stepBudget3594 A P total n m)) T):
 ltP A (A.add (pivotRow3530 A i L) L) T∧
 leP A (testBound3594 A P i L width ip m) T∧
 ltP A (sc M (sc M (A.add (testBound3594 A P i L width ip m) width))) T∧
 leP A (sc M (sc M (sc M (A.add (testBound3594 A P i L width ip m) width)))) (A.add i (stepBudget3594 A P total n m)):=by
 have hMax:=stepBoundMono3594 A P i L width ip m total n hL hW (by rwa [scEq3005 A P] at hi)
 have hEnd:leP A (stepBound3594 A P i L width ip m) T:=le_trans A C _ _ _ hMax hT
 have hTest:leP A (testBound3594 A P i L width ip m) T:=by
   apply le_trans A C _ _ _ (add_ge_left A _ _)
   exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hEnd))
 have hPaid:leP A (paidRow3530 A i L) (testBound3594 A P i L width ip m):=by
   unfold testBound3594 testEntry3522
   exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
    (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
    (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))))))
 have hCap:ltP A (A.add (pivotRow3530 A i L) L) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ hPaid hTest)
 refine ⟨hCap,hTest,?_,?_⟩
 · simp only [scEq3005 A P]
   exact lt_le_trans A C _ _ _ (lt_self_succ A C _) hEnd
 · simpa only [scEq3005 A P,stepBound3594] using hMax

#print axioms succMono3594
#print axioms addMono3594
#print axioms stepBoundShift3594
#print axioms stepBoundMono3594
#print axioms stepHorizon3594
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def Terminal3594(q b n T row W:A.α):Prop:=
 (M).bit (stateAtI M q b n T row q) W∨(M).bit (stateAtI M q b n T row (A.succ q)) W

def Roster3594(j q b n T W fh total start B:A.α):Prop:=
 ∃row,leP A row (A.add start (A.mul j B))∧
   (Terminal3594 A P q b n T row W∨
    ∃width ip remain,A.add j remain=total∧Ready3594 A P q b n T row W (A.succ j) width ip fh total remain)

-- Free [q,b,n,T,W,fh,total,start,B]; prepend j, then row.
def rosterEnv3594(A:Arithmetic.{0})(q b n T W fh total start B:A.α):A.Env:=
 fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then W else
   if j=5 then fh else if j=6 then total else if j=7 then start else B

-- after ∃row ∃width ∃ip ∃remain:
-- [remain,ip,width,row,j,q,b,n,T,W,fh,total,start,B]
def rosterReadySub3594:TS:=fun k=>
  if k=0 then .var 5 else if k=1 then .var 6 else if k=2 then .var 7 else if k=3 then .var 8 else
  if k=4 then .var 3 else if k=5 then .var 9 else if k=6 then .succ (.var 4) else if k=7 then .var 2 else
  if k=8 then .var 1 else if k=9 then .var 10 else if k=10 then .var 11 else .var 0

def rosterCoreD3594:DFormula:=.ex (dand (dle (.var 0) (.add (.var 9) (.mul (.var 1) (.var 10))))
 (dor (dor
   (bitD (.var 6) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.var 2)))
   (bitD (.var 6) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.succ (.var 2)))))
  (.ex (.ex (.ex (dand (.eq (.add (.var 4) (.var 0)) (.var 11))
     (substF rosterReadySub3594 readyD3594)))))))
def rosterD3594:DFormula:=.imp (dle (.var 0) (.var 7)) rosterCoreD3594

theorem rosterReadyEnv3594(j q b n T W fh total start B row width ip remain:A.α):
 Arithmetic.envT E (Arithmetic.push remain (Arithmetic.push ip (Arithmetic.push width (Arithmetic.push row
   (Arithmetic.push j (rosterEnv3594 A q b n T W fh total start B)))))) rosterReadySub3594=
 readyEnv3594 A q b n T row W (A.succ j) width ip fh total remain:=by
 funext k
 unfold Arithmetic.envT rosterReadySub3594
 by_cases h:k<11
 · have hJ:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10:=by omega
   rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
 · have h0:k≠0:=by omega
   have h1:k≠1:=by omega
   have h2:k≠2:=by omega
   have h3:k≠3:=by omega
   have h4:k≠4:=by omega
   have h5:k≠5:=by omega
   have h6:k≠6:=by omega
   have h7:k≠7:=by omega
   have h8:k≠8:=by omega
   have h9:k≠9:=by omega
   have h10:k≠10:=by omega
   simp only [readyEnv3594,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,if_false]
   rfl

theorem rosterExact3594(j q b n T W fh total start B:A.α):
 feval E (Arithmetic.push j (rosterEnv3594 A q b n T W fh total start B)) rosterD3594↔
 (leP A j total→Roster3594 A P j q b n T W fh total start B):=by
 unfold rosterD3594
 change (feval E _ (dle _ _)→feval E _ rosterCoreD3594)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold rosterCoreD3594 Roster3594
 apply exists_congr;intro row
 rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
 apply and_congr Iff.rfl
 rw [Arithmetic.dor_eval,Arithmetic.dor_eval]
 unfold Terminal3594
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,stateTExact3346 A P]
 apply or_congr Iff.rfl
 apply exists_congr;intro width
 apply exists_congr;intro ip
 apply exists_congr;intro remain
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,rosterReadyEnv3594 A P,readyExact3594 A P]
 rfl

include P in
theorem rosterInduction3594(q b n T W fh total start B width0 ip0:A.α)
 (hInit:Ready3594 A P q b n T start W (A.succ A.zero) width0 ip0 fh total total)
 (hAll:leP A (A.add start (A.mul total B)) T)
 (hStep:∀j row width ip remain,ltP A j total→A.add j remain=total→
   Ready3594 A P q b n T row W (A.succ j) width ip fh total remain→leP A (A.add row B) T→
   ∃r,leP A r (A.add row B)∧(Terminal3594 A P q b n T r W∨
    ∃width' ip' pred,A.add (A.succ j) pred=total∧Ready3594 A P q b n T r W (A.succ (A.succ j)) width' ip' fh total pred)):
 ∀j,leP A j total→Roster3594 A P j q b n T W fh total start B:=by
 let ρ:=rosterEnv3594 A q b n T W fh total start B
 have hb:feval E (Arithmetic.push A.zero ρ) rosterD3594:=(rosterExact3594 A P A.zero q b n T W fh total start B).mpr (fun _=>by
    refine ⟨start,?_,Or.inr ⟨width0,ip0,total,zero_add A C _,hInit⟩⟩
    rw [zero_mul A C,(C).add0];exact le_refl A C _)
 have hs:∀j,feval E (Arithmetic.push j ρ) rosterD3594→feval E (Arithmetic.push (A.succ j) ρ) rosterD3594:=by
   intro j hj
   apply (rosterExact3594 A P (A.succ j) q b n T W fh total start B).mpr
   intro hsj
   have hjlt:ltP A j total:=(succ_le_lt A C _ _).mp hsj
   obtain ⟨row,hrow,hBranch⟩:=(rosterExact3594 A P j q b n T W fh total start B).mp hj (lt_le A _ _ hjlt)
   have hEnd:leP A (A.add row B) (A.add start (A.mul (A.succ j) B)):=by
     rw [succ_mul A C,←add_assoc A C]
     exact addMono3594 A P _ _ _ _ hrow (le_refl A C _)
   have hT:leP A (A.add row B) T:=le_trans A C _ _ _ hEnd (le_trans A C _ _ _
       (add_mono_left A C _ _ _ (by rw [mul_comm A C (A.succ j) B,mul_comm A C total B];exact mul_mono_left A C _ _ _ hsj)) hAll)
   rcases hBranch with hTerm|⟨width,ip,remain,hCount,hReady⟩
   · exact ⟨row,le_trans A C _ _ _ (add_ge_left A _ _) hEnd,Or.inl hTerm⟩
   · obtain ⟨r,hr,h⟩:=hStep j row width ip remain hjlt hCount hReady hT
     exact ⟨r,le_trans A C _ _ _ hr hEnd,h⟩
 intro j hj
 exact (rosterExact3594 A P j q b n T W fh total start B).mp
   (expanded_induction A C rosterD3594 ρ hb hs j) hj

#print axioms rosterReadyEnv3594
#print axioms rosterExact3594
#print axioms rosterInduction3594
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem readyPaidAdvance3594(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m T W fh total:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (h35:35<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hExFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hExNo:StdStatusNo3514 raw q b)
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true)
 (j row width ip remain:A.α)(hj:ltP A j total)(hCount:A.add j remain=total)
 (hReady:Ready3594 A P (N q) (N b) (A.mul (N 3) m) T row W (A.succ j) width ip fh total remain)
 (hEnd:leP A (A.add row (stepBudget3594 A P total (A.mul (N 3) m) m)) T):
 let n:=A.mul (N 3) m
 ∃r,leP A r (A.add row (stepBudget3594 A P total n m))∧(Terminal3594 A P (N q) (N b) n T r W∨
    ∃width' ip' pred,A.add (A.succ j) pred=total∧Ready3594 A P (N q) (N b) n T r W (A.succ (A.succ j)) width' ip' fh total pred):=by
 dsimp only
 let n:=A.mul (N 3) m
 rcases zero_or_succ A C remain with hz|⟨pred,he⟩
 · rw [hz,(C).add0] at hCount
   exact False.elim (lt_irrefl A C _ (hCount ▸ hj))
 subst remain
 obtain ⟨hRow,hWN,hip,hRCount,hCandidate,hBase,hCHead,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩:=hReady
 have hW:(M).length (A.succ j)=sc M width:=by rw [scEq3005 A P];exact hCandidate
 have hWM:(M).bit width (A.succ j):=actual_last_bit A P _ _ hCandidate
 have hWidth:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact succMono3594 A P _ _ hWN) hm
 obtain ⟨hCapEnd,hBudget,hMore,hBound⟩:=stepHorizon3594 A P row j width ip m total n T (lt_le A _ _ hj) hWN hip hEnd
 obtain ⟨r,hLo,hHi,hEarlier,hCase⟩:=
   paidCandidateStep3586 A P raw q b inside outside states F m (A.succ j) width T row ip W fh total pred j hNon hF hFM hGrammar hW hWM
    hTrace hMachine hInner hClose hShort hOpenStates hWidth hip hTape hCHead hBase hCapEnd hCount hCapTable hOther
    hFlag8 hFlag10 hFlag12 hBudget (by omega) hOutside hSeal hRewind hEcho hFinal
    hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hFlag hWH hBase.2.2.1 hBlank hMeasured hCap
    h35 hWN hMore hOne hZero hRight hE1 hE0 hER hWidthTable hOverflow hGrow hE28 hE35 hExFlag hExNo
    hQuiet0 hQ22 hQ28 hQ35 hQuiet4
 have hLarger:leP A (sc M (sc M (sc M (A.add r width)))) (A.add row (stepBudget3594 A P total n m)):=by
   apply le_trans A C _ _ _ ?_ hBound
   simp only [scEq3005 A P]
   exact succMono3594 A P _ _ (succMono3594 A P _ _ (succMono3594 A P _ _ (addMono3594 A P _ _ _ _ hHi (le_refl A C _))))
 rcases hCase with ⟨hYes,hSt⟩|⟨hNeg,hSt,hNext⟩
 · have hr:leP A r (A.add row (stepBudget3594 A P total n m)):=by
     apply le_trans A C _ _ _ (add_ge_left A _ _)
     have hS:leP A (A.add r width) (sc M (sc M (sc M (A.add r width)))):=by
        simp only [scEq3005 A P]
        exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _)))
     exact le_trans A C _ _ _ hS hLarger
   exact ⟨r,hr,Or.inl (Or.inl hSt)⟩
 · rcases hNext with ⟨r',width',ip',_,hr',hW',hCan',hip',hBase',hCHead',hTape',hWH',hM',hB',hFlag',hCap'⟩|⟨hEx,hExSt⟩
   · have hrMax:=le_trans A C _ _ _ hr' hLarger
     have hCount':A.add (A.succ j) pred=total:=by rwa [succ_add A C,←(C).addS]
     have hPred:leP A pred total:=by rw [←hCount'];exact add_ge_right A C _ _
     exact ⟨r',hrMax,Or.inr ⟨width',ip',pred,hCount',le_trans A C _ _ _ hrMax hEnd,hW',hip',hPred,hCan',hBase',hCHead',hWH',hFlag',hCap',hTape',hB',hM'⟩⟩
   · have hQ:N (q+1)=A.succ (N q):=numSucc2973 A P q
     exact ⟨sc M (sc M (sc M (A.add r width))),hLarger,Or.inl (Or.inr (hQ ▸ hExSt))⟩
#print axioms readyPaidAdvance3594
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem actualPaidRoster3594(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m T W fh total:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (h35:35<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hOne:StdCarryOne3506 raw q b)(hZero:StdCarryZero3506 raw q b)(hRight:StdRight3506 raw q b)
 (hE1:StdWidthEcho3514 raw q b 22 1)(hE0:StdWidthEcho3514 raw q b 22 0)
 (hER:∀tr:Nat,tr≤2→StdWidthEcho3514 raw q b 27 tr)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hOverflow:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)
 (hGrow:StdGrow3426 raw q b)(hE28:StdWidthEcho3514 raw q b 28 2)(hE35:StdWidthEcho3514 raw q b 35 0)
 (hExFlag:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5)(hExNo:StdStatusNo3514 raw q b)
 (hQuiet0:∀s∈[22,27],StdQuietTape3538 raw q b s 0 true)
 (hQ22:StdFlagQuiet3530 raw q b 22)(hQ28:StdFlagGuard3586 raw q b 28)(hQ35:StdFlagQuiet3530 raw q b 35)
 (hQuiet4:∀s∈[22,27,28,35],StdQuietTape3538 raw q b s 4 true)

 (start width0 ip0:A.α)
 (hInit:Ready3594 A P (N q) (N b) (A.mul (N 3) m) T start W (A.succ A.zero) width0 ip0 fh total total)
 (hAll:leP A (A.add start (A.mul total (stepBudget3594 A P total (A.mul (N 3) m) m))) T):
 ∀j,leP A j total→Roster3594 A P j (N q) (N b) (A.mul (N 3) m) T W fh total start (stepBudget3594 A P total (A.mul (N 3) m) m):=by
 apply rosterInduction3594 A P _ _ _ _ _ _ _ _ _ _ _ hInit hAll
 exact readyPaidAdvance3594 A P raw q b inside outside states F m T W fh total hNon hF hFM hGrammar hTrace
   hMachine hInner hClose hShort hOpenStates hCapTable hOther hFlag8 hFlag10 hFlag12 h35 hOutside hSeal hRewind hEcho hFinal
   hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hOne hZero hRight hE1 hE0 hER hWidthTable hOverflow hGrow hE28 hE35
   hExFlag hExNo hQuiet0 hQ22 hQ28 hQ35 hQuiet4
#print axioms actualPaidRoster3594
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem spentRosterExit3594(raw:List Bool)(q b:Nat)(hq:35<q)
 (F m T W fh total start:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hCapTable:StdCapConsume3522 raw q b)(hSpent:StdCapRow3402 raw q b 10 2 5 2 1)
 (hOther:StdCapOther3530 raw q b)(hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)
 (hRoster:Roster3594 A P total (N q) (N b) (A.mul (N 3) m) T W fh total start (stepBudget3594 A P total (A.mul (N 3) m) m))
 (hAll:leP A (A.add start (A.mul (A.succ total) (stepBudget3594 A P total (A.mul (N 3) m) m))) T):
 let n:=A.mul (N 3) m
 let B:=stepBudget3594 A P total n m
 ∃r,leP A r (A.add start (A.mul (A.succ total) B))∧
   (Terminal3594 A P (N q) (N b) n T r W∨
    ((M).bit (stateAtI M (N q) (N b) n T r (N 5)) W∧FlagZero3530 A P (N q) (N b) n T r W fh∧
     CapTape3522 A P (N q) (N b) n T r W total A.zero)):=by
 dsimp only
 let n:=A.mul (N 3) m
 let B:=stepBudget3594 A P total n m
 obtain ⟨row,hrow,hBranch⟩:=hRoster
 have hEnd:leP A (A.add row B) (A.add start (A.mul (A.succ total) B)):=by
   rw [succ_mul A C,←add_assoc A C]
   exact addMono3594 A P _ _ _ _ hrow (le_refl A C _)
 rcases hBranch with hTerm|⟨width,ip,remain,hCount,hReady⟩
 · exact ⟨row,le_trans A C _ _ _ (add_ge_left A _ _) hEnd,Or.inl hTerm⟩
 · have he:remain=A.zero:=add_cancel_left A C _ _ _ (hCount.trans ((C).add0 _).symm)
   subst remain
   obtain ⟨hRow,hWN,hip,hRem,hCandidate,hBase,hCHead,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩:=hReady
   have hWidth:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact succMono3594 A P _ _ hWN) hm
   have hw:leP A width T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
   have hT:leP A (A.add row B) T:=le_trans A C _ _ _ hEnd hAll
   obtain ⟨hCapEnd,hBudget,hMore,hBound⟩:=stepHorizon3594 A P row total width ip m total n T (le_refl A C _) hWN hip hT
   have hSeek:ltP A (seekRow3530 A row total) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
      (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hCapEnd))
   have hEx:=spentEnvelope3530 A P raw q b (by omega) n T row W F ip total (sc M width) width fh hTrace hSeek hip hp hWidth hw hf
     hCap hBase hCHead hWH hFlag hCapTable hSpent hOther hFlag8 hFlag10
   have hP:leP A (A.succ (seekRow3530 A row total)) (paidRow3530 A row total):=by
     unfold paidRow3530 pivotRow3530
     exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
   have hPaid:leP A (paidRow3530 A row total) (testBound3594 A P row total width ip m):=by
     unfold testBound3594 testEntry3522
     exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))))))
   have hTestGe:leP A (testBound3594 A P row total width ip m) (sc M (sc M (sc M (A.add (testBound3594 A P row total width ip m) width)))):=by
     simp only [scEq3005 A P]
     exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _))))
   have hLocal:leP A (A.succ (seekRow3530 A row total)) (A.add row B):=
     le_trans A C _ _ _ hP (le_trans A C _ _ _ hPaid (le_trans A C _ _ _ hTestGe hBound))
   exact ⟨A.succ (seekRow3530 A row total),le_trans A C _ _ _ hLocal hEnd,Or.inr ⟨hEx.1.1,hEx.2.2.2,hEx.2.1⟩⟩
#print axioms spentRosterExit3594
end ATG.PAResearch.L3554
