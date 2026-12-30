import ShiftGrid2989
import OneHot2989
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

include P in
theorem anyHeadAddr2989(q b n T i j p:A.α):
    headAtI M q b n T i j p=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (rowAddr2965 A (headBase2973 A P q n) (A.succ T) j p):=by
  unfold headAtI rowBaseI rowAddr2965 rankSize2965 width2965 headBase2973 qSize2973 sc
  change A.add (A.add (A.mul (A.add q (num M 2)) b) (A.mul i (A.add (rowSizeI M q n T) A.zero)))
    (A.add (A.add (A.add q (num M 2)) (A.add n (num M 2))) (A.add (A.mul j (A.add T (oneA A))) p))=_
  rw [add_one A C,add_assoc A C (A.add (A.add q (num M 2)) (A.add n (num M 2)))]

-- Actual one-hot fields on a shifted carry row. The local cursor k
-- selects the tape0 head, while the physical row is start+k.
include P in
theorem shiftedOneHot2989(q b n T x W h s start k:A.α)
    (hs:ltP A s (qSize2973 A P q))(hh:ltP A h (A.add n (num M 2)))
    (hk:ltP A k T)
    (hctrl:∀off,ltP A off (cellBase2965 A P q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start k) off) W↔
        feval E (Arithmetic.push off (Arithmetic.push k (carryParams2965 A n x
          (cellBase2965 A P q n T) (controlsEnv2973 A (qSize2973 A P q)
            (headBase2973 A P q n) (A.succ T) h s)))) controlD2973)):
    (∀a,ltP A a (qSize2973 A P q)→((M).bit (stateAtI M q b n T (A.add start k) a) W↔a=s))∧
    (∀a,ltP A a (A.add n (num M 2))→((M).bit (inputAtI M q b n T (A.add start k) a) W↔a=h))∧
    (∀j p,ltP A j (num M 5)→leP A p T→
      ((M).bit (headAtI M q b n T (A.add start k) j p) W↔
        (j=A.zero∧p=A.succ k)∨(ltP A A.zero j∧p=A.zero))):=by
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  have hbase:leP A QB HB:=add_ge_left A _ _
  have hkT:ltP A (A.succ k) (A.succ T):=by
    obtain ⟨d,hd⟩:=hk
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hhb:ltP A (A.add QB h) HB:=add_lt_mono_left A C _ _ QB hh
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [stateAddr2973 A P,hctrl _ (stateBelow2973 A P q n T a ha),controlExact2973 A P]
    change (ltP A a (cellBase2965 A P q n T)∧ctlSpec2989 A P QB HB (A.succ T) h s k a)↔_
    rw [stateCtl2989 A P QB HB _ _ _ _ _ hbase ha]
    exact ⟨And.right,fun he=>⟨stateBelow2973 A P q n T a ha,he⟩⟩
  · intro a ha
    rw [inputAddr2973 A P,hctrl _ (inputBelow2973 A P q n T a ha),controlExact2973 A P]
    change (ltP A (A.add QB a) (cellBase2965 A P q n T)∧ctlSpec2989 A P QB HB (A.succ T) h s k (A.add QB a))↔_
    rw [inputCtl2989 A P QB HB _ _ _ _ _ hs (add_ge_left A _ _)
      (add_lt_mono_left A C _ _ QB ha)]
    exact ⟨fun he=>add_cancel_left A C _ _ _ he.2,
      fun he=>⟨inputBelow2973 A P q n T a ha,congrArg (A.add QB) he⟩⟩
  · intro j p hj hp
    let off:=rowAddr2965 A HB (A.succ T) j p
    have hoff:ltP A off (cellBase2965 A P q n T):=by
      change ltP A off (A.add HB (A.mul (num M 5) (A.succ T)))
      exact rowAddrBound2965 A P _ _ _ _ _ hj ((lt_succ_le A C _ _).mpr hp)
    rw [anyHeadAddr2989 A P,hctrl _ hoff,controlExact2973 A P]
    change (ltP A off (cellBase2965 A P q n T)∧
      ctlSpec2989 A P QB HB (A.succ T) h s k off)↔_
    rw [headCtl2989 A P QB HB _ _ _ _ _ _ hbase hs hhb hkT
      ((lt_succ_le A C _ _).mpr hp) hj (succ_pos A C _)]
    exact ⟨And.right,fun he=>⟨hoff,he⟩⟩

#print axioms anyHeadAddr2989
#print axioms shiftedOneHot2989
end ATG.PAResearch.L2781
