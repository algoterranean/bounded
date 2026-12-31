import WorkOffsets3245
namespace ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem qSizeSucc3245(q:A.α):qSize2973 A P q=A.succ (sc M q):=by
  unfold qSize2973
  rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _,(C).addS]
  rfl
include P in
theorem stateOffBelow3245(q n T s:A.α)(hs:leP A s (sc M q)):
    ltP A s (headBase2973 A P q n):=
  by
  exact lt_le_trans A C _ _ _ ((qSizeSucc3245 A P q).symm ▸ (lt_succ_le A C _ _).mpr hs) (add_ge_left A _ _)
include P in
theorem inputOffBelow3245(q n T h:A.α)(hh:leP A h (sc M n)):
    ltP A (A.add (qSize2973 A P q) h) (headBase2973 A P q n):=by
  have hn:A.add n (num M 2)=A.succ (sc M n):=qSizeSucc3245 A P n
  exact add_lt_mono_left A C _ _ _ (hn.symm ▸ (lt_succ_le A C _ _).mpr hh)
include P in
theorem headOffBound3245(q n T j p:A.α)(hj:ltP A j (num M 5))(hp:leP A p T):
    ltP A (headOff3245 A (headBase2973 A P q n) (A.succ T) j p) (width2965 A P q n T):=by
  have hb:=offsetHeadBound3197 A P (headBase2973 A P q n) (A.succ T) j p hj ((lt_succ_le A C _ _).mpr hp)
  have hc:cellBase2965 A P q n T=A.add (headBase2973 A P q n) (A.mul (num M 5) (A.succ T)):=rfl
  unfold headOff3245
  rw [←hc] at hb
  rw [widthExact2965 A P]
  exact lt_le_trans A C _ _ _ hb (add_ge_left A _ _)
include P in
theorem cellOffBound3245(q n T j p r:A.α)(hj:ltP A j (num M 5))(hp:leP A p T)
    (hr:r=A.zero∨r=oneA A):
    ltP A (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j p r) (width2965 A P q n T):=by
  unfold cellOff3245
  rw [widthExact2965 A P, numTwo2965 A P]
  exact add_lt_mono_left A C _ _ _ (cellOffsetBound2973 A P T _ r (cellIndexBound2973 A P T j p hj hp) hr)
include P in
theorem headAddress3245(q b n T i j p:A.α):
    headAtI M q b n T i j p=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (headOff3245 A (headBase2973 A P q n) (A.succ T) j p):=by
  unfold headAtI headOff3245 rowAddr2965 rowBaseI rankSize2965 width2965 headBase2973 qSize2973
  rw [scEq3005 A P]
  rfl
include P in
theorem cellAddress3245(q b n T i j p:A.α):
    cellAtI M q b n T i j p=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j p A.zero):=by
  rw [allCellAddr2973 A P]
  unfold cellOff3245 prependBit cellIndex2973
  rw [numTwo2965 A P]
include P in
theorem cellLowAddress3245(q b n T i j p:A.α):
    sc M (cellAtI M q b n T i j p)=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j p (oneA A)):=by
  rw [allCellAddrLow2973 A P]
  unfold cellOff3245 prependBit cellIndex2973
  rw [numTwo2965 A P]
#print axioms qSizeSucc3245
#print axioms stateOffBelow3245
#print axioms inputOffBelow3245
#print axioms headOffBound3245
#print axioms cellOffBound3245
#print axioms headAddress3245
#print axioms cellAddress3245
#print axioms cellLowAddress3245
end ATG.PAResearch.L3245
