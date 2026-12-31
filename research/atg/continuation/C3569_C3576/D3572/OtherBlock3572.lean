import FullBlock3572
import MeasureSyntax3386
namespace ATG.PAResearch.D3572
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
include P in
theorem actualFullBlockUnchanged3572(q b n T start e W F j s0 m d ip:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hData:DataTable3540 A P q b e W j parity)
 (hDataEcho:DataEchoTable3572 A P q b e j parity (if parity then 0 else 2))
 (hEnd:EndBlockTable3556 A P q b e W (divState3540 A P j) (roundState3564 A P j 2) true parity)
 (hSrcEnd:MarkerEchoTable3572 A P q b e j 1 (if parity then 2 else 0))
 (hBack:BackTable3548 A P q b e W (roundState3564 A P j 2))
 (hExit:BackExitTable3548 A P q b e W (roundState3564 A P j 2) (divState3540 A P j) false parity)
 (hSrcBack:EchoTable3564 A P q b e j [2] (if parity then 2 else 0))
 (hDstBack:EchoTable3564 A P q b e j [2] (if parity then 0 else 2))
 (hq:ltP A (divState3540 A P j) q)(hqB:ltP A (roundState3564 A P j 2) q)
 (hTime:leP A (A.add (sc M (A.add start m)) (A.succ m)) T)
 (hS:leP A (A.add s0 m) T)(hSize:leP A (A.succ m) T)(hD:leP A (sc M (A.succ d)) T)
 (hip:leP A ip (sc M n))
 (hInit:SweepCore3540 A P A.zero m q b n T start W (divState3540 A P j) s0 (sc M A.zero) parity)
 (hLeft:twoBits3346 A P W (cellAtI M q b n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ m)))
 (hhD:(M).bit (headAtI M q b n T start (dstLane3556 A P parity) (A.succ d)) W)
 (hInput:(M).bit (inputAtI M q b n T start ip) W)
 (u:Nat)(hu:u<5)(old:A.α)(ho:leP A old T)
 (hOther1:EchoTable3564 A P q b e j [1] u)(hOther2:EchoTable3564 A P q b e j [2] u)
 (hhOther:(M).bit (headAtI M q b n T start (num M u) old) W):
 let z:=A.add (sc M (A.add start m)) (A.succ m)
 (M).bit (headAtI M q b n T z (num M u) old) W∧
 RowCells3572 A P q b n T start z W (num M u):=by
 let row:=A.add start m
 let t:=sc M row
 let z:=A.add t (A.succ m)
 have htime2:leP A t T:=le_trans A C _ _ _ (add_ge_left A _ _) hTime
 have hrowLt:ltP A row T:=lt_le_trans A C _ _ _ (by rw [show t=A.succ row from scEq3005 A P row];exact lt_self_succ A C _) htime2
 have htime1:leP A row T:=lt_le A _ _ hrowLt
 have htimeB:leP A (A.add t m) T:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ t (lt_self_succ A C m))) hTime
 have hBasePos:A.add (sc M A.zero) m=A.succ m:=by rw [scEq3005 A P,succ_add A C,zero_add A C]
 have hB:leP A (A.add (sc M A.zero) m) T:=hBasePos.symm ▸ hSize
 have hD':leP A (A.succ d) T:=lt_le A _ _ (lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) hD)
 have hsLegal:(if parity then 2 else 0)<5:=by cases parity <;> decide
 have hdLegal:(if parity then 0 else 2)<5:=by cases parity <;> decide
 have hdLane:num M (if parity then 0 else 2)=dstLane3556 A P parity:=by cases parity <;> rfl
 have hsLane:num M (if parity then 2 else 0)=srcLane3540 A P parity:=rfl
 have hRun:=allDivideRows3564 A P m q b n T start e W F j s0 (sc M A.zero) parity hTrace hData hq htime1 hS hB hInit m (le_refl A C _)
 obtain ⟨hst,hsH,hbH,hd⟩:=hRun
 rw [hBasePos] at hbH
 have hKeepS:=actualDataMovingInterval3572 A P m q b n T start e W F j s0 (sc M A.zero) parity (if parity then 2 else 0) (Or.inl rfl) hTrace hData hq htime1 hS hB hInit m (le_refl A C _)
 have hKeepB:=actualDataMovingInterval3572 A P m q b n T start e W F j s0 (sc M A.zero) parity 1 (Or.inr rfl) hTrace hData hq htime1 hS hB hInit m (le_refl A C _)
 have hKeepD:=actualDataEchoInterval3572 A P m q b n T start e W F j (A.succ d) ip s0 (sc M A.zero) parity (if parity then 0 else 2) hdLegal hTrace hDataEcho hData hq htime1 hS hB hInit hD' hip (hdLane.symm ▸ hhD) hInput m (le_refl A C _)
 have hRight1:pairAtI M W (cellAtI M q b n T row (num M 1) (A.succ m)) (num M 2):=
   (movingPair3572 A P m q b n T start W 1 _ _ hSize hKeepB).mp (Or.inr (Or.inr ⟨rfl,hRight.1,hRight.2⟩))
 have hMarker:=actualBlockEnd3556 A P q b n T e W F row (divState3540 A P j) (roundState3564 A P j 2) m d (A.add s0 m) true parity
   hTrace hEnd hq hrowLt hSize hD' hS hst hbH hRight1 (hdLane ▸ hKeepD.1) hsH (by intro h;cases h)
 obtain ⟨hst2,hbH2,hbKeep2,hdH2,hdWrite,hdKeep2⟩:=hMarker
 obtain ⟨hsH2,hI2,hsKeep2⟩:=actualMarkerEchoStep3572 A P q b n T e W F row j (A.add s0 m) ip (A.succ m) 1 (if parity then 2 else 0) hsLegal hTrace hSrcEnd hrowLt hq hst hSize hbH hRight1 hS hip (hsLane.symm ▸ hsH) hKeepD.2.1
 have hBaseCells:RowCells3572 A P q b n T start t W (num M 1):=rowCellsTrans3572 A P q b n T start row t W (num M 1) hKeepB hbKeep2
 have hInitBack:BackCore3548 A P A.zero m q b n T t W (roundState3564 A P j 2) m:=by
   unfold BackCore3548
   rw [(C).add0]
   refine ⟨hst2,⟨m,(C).add0 _,hbH2⟩,?_,?_,?_⟩
   · intro p hp
     have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize)
     have hbp:A.add (sc M A.zero) p=A.succ p:=by rw [scEq3005 A P,succ_add A C,zero_add A C]
     have ⟨h0,h1⟩:=hbKeep2 (A.succ p) hpt
     have hOne:oneBits3346 A P W (cellAtI M q b n T row (num M 1) (A.succ p)):=hbp ▸ (hd p hp).2
     exact ⟨fun h=>hOne.1 (h0.mpr h),h1.mp hOne.2⟩
   · obtain ⟨h0,h1⟩:=hBaseCells A.zero (zero_le A C _)
     exact ⟨h0.mp hLeft.1,fun h=>hLeft.2 (h1.mpr h)⟩
   · obtain ⟨h0,h1⟩:=hBaseCells _ hSize
     exact ⟨h0.mp hRight.1,fun h=>hRight.2 (h1.mpr h)⟩
 have hBackRows:=allBaseBackRows3564 A P m q b n T t e W F (roundState3564 A P j 2) m hTrace hBack hqB htimeB (le_refl A C _) hSize hInitBack
 have hBackStates:∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add t k) (roundState3564 A P j 2)) W:=fun k hk=>(hBackRows k hk).1

 have hFirstStates:∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P j 1)) W:=
   fun k hk=>(allDivideRows3564 A P m q b n T start e W F j s0 (sc M A.zero) parity hTrace hData hq htime1 hS hB hInit k hk).1
 have htimeFirst:leP A (A.add start (A.succ m)) T:=by rw [←shiftedSucc2989 A P];exact htime2
 have hOtherFirst:=echoWholePhase3564 A P m q b n T start e W F j old ip 1 u hu hTrace hOther1 hq htimeFirst hFirstStates ho hip hhOther hInput
 have he:A.add start (A.succ m)=t:=(shiftedSucc2989 A P start m).symm
 have hhOther2:(M).bit (headAtI M q b n T t (num M u) old) W:=he ▸ hOtherFirst.1
 have hiOther2:(M).bit (inputAtI M q b n T t ip) W:=he ▸ hOtherFirst.2.1
 have hOtherLast:=echoWholePhase3564 A P m q b n T t e W F j old ip 2 u hu hTrace hOther2 hqB hTime hBackStates ho hip hhOther2 hiOther2
 have hKeepFirst:RowCells3572 A P q b n T start t W (num M u):=by
   intro p hp
   rw [←he]
   exact hOtherFirst.2.2 p hp
 exact ⟨hOtherLast.1,rowCellsTrans3572 A P q b n T start t z W _ hKeepFirst hOtherLast.2.2⟩
#print axioms actualFullBlockUnchanged3572
end ATG.PAResearch.D3572
