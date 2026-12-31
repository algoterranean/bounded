import RowLayout3603
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem rowActEnd3603(q z:A.α):
 rowAct3603 A P (unaryDest3531 A q z) (num M 12)=rowLen3523 A P q z:=by
 rw [rowActMul3603 A P,rowLenUnary3531 A P]
 have h:num M 16=A.add (num M 4) (num M 12):=numAdd2973 A P 4 12
 rw [h,add_assoc A C (num M 4),add_comm A C (A.mul (num M 2) (unaryDest3531 A q z)) (num M 12),←add_assoc A C (num M 4)]
include P in
theorem rowActBound3603(q z j:A.α)(hj:ltP A j (num M 12)):
 ltP A (rowAct3603 A P (unaryDest3531 A q z) j) (rowLen3523 A P q z):=by
 rw [←rowActEnd3603 A P]
 exact add_lt_mono_left A C _ _ _ hj

include P in
theorem physicalStrokeAddr3603(o k:A.α):
 A.succ (A.add o (rowHead3603 A P k))=pairPos3587 A (afterTag3587 A (A.succ o)) k:=by
 unfold rowHead3603 pairPos3587 afterTag3587
 rw [numSucc2973 A P 1,numSucc2973 A P 0,←add_assoc A C,(C).addS,(C).addS,show num M 0=A.zero from rfl,(C).add0]
 simp only [succ_add A C]
include P in
theorem physicalStrokeLowAddr3603(o k:A.α):
 A.succ (A.add o (A.succ (rowHead3603 A P k)))=A.succ (pairPos3587 A (afterTag3587 A (A.succ o)) k):=by
 rw [(C).addS,physicalStrokeAddr3603 A P]
include P in
theorem physicalActionAddr3603(o d j:A.α):
 A.succ (A.add o (rowAct3603 A P d j))=A.add (actionBase3587 A (A.succ o) d) j:=by
 unfold rowAct3603 actionBase3587 afterDest3587 afterTag3587
 rw [←add_assoc A C o,(C).addS,(C).addS,physicalStrokeAddr3603 A P]
 simp only [succ_add A C]
 rfl

-- Actual complete unary destination and delimiter cells, for old source
-- row r in represented expanded p, under genuine physical code readback.
include P in
theorem physicalUnaryLayout3603(V:A.α→A.α→A.α)(q b e da dc oa oc count p r:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc count)→((M).bit idx p↔WholeBit3531 A P (beta E oa oc count) count q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc count) p)(hr:ltP A r count):
 let d:=unaryDest3531 A q (beta E da dc r)
 let base:=afterTag3587 A (A.succ (beta E oa oc r))
 (∀k,ltP A k d→V (num M 3) (pairPos3587 A base k)=num M 0∧
  V (num M 3) (A.succ (pairPos3587 A base k))=num M 1)∧
 V (num M 3) (pairPos3587 A base d)=num M 1∧
 V (num M 3) (A.succ (pairPos3587 A base d))=num M 0:=by
 dsimp only
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let o:=beta E oa oc r
 have hBound:ltP A (A.succ (rowHead3603 A P d)) (rowLen3523 A P q z):=by rw [←rowActEnd3603 A P];exact rowActGtLow3603 A P d _
 have hRead(j:A.α)(hj:ltP A j (rowLen3523 A P q z)):
   V (num M 3) (A.succ (A.add o j))=(if RowBit3523 A P j z q b e r d then num M 1 else A.zero):=
   actualExpandedCell3587 A P V q b e da dc oa oc count p r j ho hb hCode hr hj
 refine ⟨?_,?_,?_⟩
 · intro k hk
   have hl:ltP A (A.succ (rowHead3603 A P k)) (rowLen3523 A P q z):=
     lt_trans A C _ _ _ (rowLowLtHead3603 A P k d hk) (lt_trans A C _ _ _ (lt_self_succ A C _) hBound)
   have hhigh:=hRead (rowHead3603 A P k) (lt_trans A C _ _ _ (lt_self_succ A C _) hl)
   have hlow:=hRead (A.succ (rowHead3603 A P k)) hl
   rw [physicalStrokeAddr3603 A P,if_neg (rowStrokeHigh3603 A P z q b e r d k hk)] at hhigh
   rw [physicalStrokeLowAddr3603 A P,if_pos (rowStrokeLow3603 A P z q b e r d k hk)] at hlow
   exact ⟨hhigh,hlow⟩
 · have h:=hRead (rowHead3603 A P d) (lt_trans A C _ _ _ (lt_self_succ A C _) hBound)
   rw [physicalStrokeAddr3603 A P,if_pos (rowTermHigh3603 A P z q b e r d)] at h;exact h
 · have h:=hRead (A.succ (rowHead3603 A P d)) hBound
   rw [physicalStrokeLowAddr3603 A P,if_neg (rowTermLow3603 A P z q b e r d)] at h;exact h
include P in
theorem physicalActionLayout3603(V:A.α→A.α→A.α)(q b e da dc oa oc count p r j:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc count)→((M).bit idx p↔WholeBit3531 A P (beta E oa oc count) count q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc count) p)(hr:ltP A r count)(hj:ltP A j (num M 12)):
 V (num M 3) (A.add (actionBase3587 A (A.succ (beta E oa oc r)) (unaryDest3531 A q (beta E da dc r))) j)=
  (if (M).bit (A.add (A.add (sCodeRow M q b r) b) j) e then num M 1 else A.zero):=by
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 have h:=actualExpandedCell3587 A P V q b e da dc oa oc count p r (rowAct3603 A P d j) ho hb hCode hr
   (rowActBound3603 A P q z j hj)
 rw [physicalActionAddr3603 A P] at h
 change V (num M 3) (A.add (actionBase3587 A (A.succ (beta E oa oc r)) d) j)=(if RowBit3523 A P (rowAct3603 A P d j) z q b e r d then num M 1 else A.zero) at h
 by_cases he:(M).bit (A.add (A.add (sCodeRow M q b r) b) j) e
 · have hh:RowBit3523 A P (rowAct3603 A P d j) z q b e r d:=(rowActionBit3603 A P z q b e r d j hj).mpr he
   rw [if_pos hh] at h
   simpa [he] using h
 · have hh:¬RowBit3523 A P (rowAct3603 A P d j) z q b e r d:=fun hh=>he ((rowActionBit3603 A P z q b e r d j hj).mp hh)
   rw [if_neg hh] at h
   simpa [he] using h
#print axioms rowActEnd3603
#print axioms rowActBound3603
#print axioms physicalStrokeAddr3603
#print axioms physicalStrokeLowAddr3603
#print axioms physicalActionAddr3603
#print axioms physicalUnaryLayout3603
#print axioms physicalActionLayout3603
end ATG.PAResearch.Z3603
