import JointGrid2973
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Actual literal control rule after its exact grammar interpretation.
def ctlSpec2989(QB HB stride h s i off:A.α):Prop:=
  off=s∨off=A.add QB h∨off=A.add HB (A.succ i)∨
    ∃j,ltP A A.zero j∧ltP A j (num M 5)∧off=A.add HB (A.mul j stride)

include P in
theorem stateCtl2989(QB HB stride h s i off:A.α)(hbase:leP A QB HB)
    (hoff:ltP A off QB):
    ctlSpec2989 A P QB HB stride h s i off↔off=s:=by
  constructor
  · rintro (hs|hh|hh|⟨j,_,_,hh⟩)
    · exact hs
    · exact False.elim (lt_not_le A C _ _ hoff (hh.symm ▸ add_ge_left A _ _))
    · exact False.elim (lt_not_le A C _ _ hoff
        (hh.symm ▸ le_trans A C _ _ _ hbase (add_ge_left A _ _)))
    · exact False.elim (lt_not_le A C _ _ hoff
        (hh.symm ▸ le_trans A C _ _ _ hbase (add_ge_left A _ _)))
  · exact Or.inl

include P in
theorem inputCtl2989(QB HB stride h s i off:A.α)(hs:ltP A s QB)
    (hoff:leP A QB off)(hhi:ltP A off HB):
    ctlSpec2989 A P QB HB stride h s i off↔off=A.add QB h:=by
  constructor
  · rintro (he|he|he|⟨j,_,_,he⟩)
    · exact False.elim (lt_not_le A C _ _ hs (he ▸ hoff))
    · exact he
    · exact False.elim (lt_not_le A C _ _ hhi (he.symm ▸ add_ge_left A _ _))
    · exact False.elim (lt_not_le A C _ _ hhi (he.symm ▸ add_ge_left A _ _))
  · exact fun he=>Or.inr (Or.inl he)

-- Exact other-head slots cannot overlap: actual PA quotient/remainder
-- uniqueness for tape row positions j*stride+p, with p<stride.
include P in
theorem headCtl2989(QB HB stride h s i j p:A.α)
    (hbase:leP A QB HB)(hs:ltP A s QB)(hh:ltP A (A.add QB h) HB)
    (hi:ltP A (A.succ i) stride)(hp:ltP A p stride)(hj:ltP A j (num M 5))
    (hstride:ltP A A.zero stride):
    ctlSpec2989 A P QB HB stride h s i (rowAddr2965 A HB stride j p)↔
      (j=A.zero∧p=A.succ i)∨(ltP A A.zero j∧p=A.zero):=by
  have hge:leP A HB (rowAddr2965 A HB stride j p):=
    le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  have hzero(k:A.α):rowAddr2965 A HB stride A.zero k=A.add HB k:=by
    unfold rowAddr2965;rw [zero_mul A C,(C).add0]
  have hone(k:A.α):rowAddr2965 A HB stride k A.zero=A.add HB (A.mul k stride):=by
    unfold rowAddr2965;rw [(C).add0]
  constructor
  · rintro (he|he|he|⟨k,hk,_,he⟩)
    · exact False.elim (lt_not_le A C _ _ hs (he ▸ le_trans A C _ _ _ hbase hge))
    · exact False.elim (lt_not_le A C _ _ hh (he ▸ hge))
    · rw [←hzero] at he
      exact Or.inl (rowAddrInject2965 A P _ _ _ _ _ _ hp hi he)
    · rw [←hone] at he
      obtain ⟨heq,hp0⟩:=rowAddrInject2965 A P _ _ _ _ _ _ hp hstride he
      exact Or.inr ⟨heq.symm ▸ hk,hp0⟩
  · rintro (⟨rfl,rfl⟩|⟨hj0,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl (hzero _)))
    · exact Or.inr (Or.inr (Or.inr ⟨j,hj0,hj,hone j⟩))

-- Complete one-hot characterization of the old state and input fields
-- for the same actual grid W using the exact literal control rule.
include P in
theorem stateInputOneHot2989(q b n T x W h s i:A.α)
    (hs:ltP A s (qSize2973 A P q))(hh:ltP A h (A.add n (num M 2)))
    (hi:leP A i T)
    (hW:wholeCarryRule2973 A P q b n T x W controlD2973
      (controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s)):
    (∀a,ltP A a (qSize2973 A P q)→((M).bit (stateAtI M q b n T i a) W↔a=s))∧
    (∀a,ltP A a (A.add n (num M 2))→((M).bit (inputAtI M q b n T i a) W↔a=h)):=by
  let ρ:=controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s
  constructor
  · intro a ha
    rw [stateAddr2973 A P,wholeRuleControl2973 A P _ _ _ _ _ _ _ _ _ _ hi
        (stateBelow2973 A P q n T a ha) hW,controlExact2973 A P]
    change (ltP A a (cellBase2965 A P q n T)∧ctlSpec2989 A P
      (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s i a)↔_
    rw [stateCtl2989 A P (qSize2973 A P q) (headBase2973 A P q n) _ _ _ _ _ (add_ge_left A _ _) ha]
    exact ⟨And.right,fun he=>⟨stateBelow2973 A P q n T a ha,he⟩⟩
  · intro a ha
    rw [inputAddr2973 A P,wholeRuleControl2973 A P _ _ _ _ _ _ _ _ _ _ hi
      (inputBelow2973 A P q n T a ha) hW,controlExact2973 A P]
    let QB:=qSize2973 A P q
    let HB:=headBase2973 A P q n
    change (ltP A (A.add QB a) (cellBase2965 A P q n T)∧
      ctlSpec2989 A P QB HB (A.succ T) h s i (A.add QB a))↔_
    have hhi:ltP A (A.add QB a) HB:=add_lt_mono_left A C _ _ QB ha
    rw [inputCtl2989 A P _ _ _ _ _ _ _ hs (add_ge_left A _ _) hhi]
    constructor
    · intro he
      exact add_cancel_left A C _ _ _ he.2
    · intro he
      exact ⟨inputBelow2973 A P q n T a ha,congrArg (A.add QB) he⟩

#print axioms stateCtl2989
#print axioms inputCtl2989
#print axioms headCtl2989
#print axioms stateInputOneHot2989
end ATG.PAResearch.L2781
