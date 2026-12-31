import ExpandedRead3587
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 9000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem sourceTagBit03595(z q b e r d:A.α):
 RowBit3523 A P A.zero z q b e r d↔z=A.succ q:=by
 constructor
 · intro h;rcases h with h|h|h|h|h
   · exact h.2
   · have hn:num M 0=num M 1:=h.1
     have he:=numInj2981 A P hn;omega
   · obtain ⟨i,hi,he⟩:=h
     have hl:leP A (num M 3) A.zero:=by rw [he];exact add_ge_left A _ _
     exact False.elim (lt_not_le A C _ _ (numLt3362 A P 0 3 (by decide)) hl)
   · have hl:leP A (num M 2) A.zero:=by rw [h];exact add_ge_left A _ _
     exact False.elim (lt_not_le A C _ _ (numLt3362 A P 0 2 (by decide)) hl)
   · obtain ⟨i,hi,he,_⟩:=h
     have hl:leP A (num M 4) A.zero:=by rw [he];exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
     exact False.elim (lt_not_le A C _ _ (numLt3362 A P 0 4 (by decide)) hl)
 · intro h;exact Or.inl ⟨rfl,h⟩
include P in
theorem sourceTagBit13595(z q b e r d:A.α):
 RowBit3523 A P (num M 1) z q b e r d↔z=q:=by
 constructor
 · intro h;rcases h with h|h|h|h|h
   · have hn:num M 1=num M 0:=h.1
     have he:=numInj2981 A P hn;omega
   · exact h.2
   · obtain ⟨i,hi,he⟩:=h
     have hl:leP A (num M 3) (num M 1):=by rw [he];exact add_ge_left A _ _
     exact False.elim (lt_not_le A C _ _ (numLt3362 A P 1 3 (by decide)) hl)
   · have hl:leP A (num M 2) (num M 1):=by rw [h];exact add_ge_left A _ _
     exact False.elim (lt_not_le A C _ _ (numLt3362 A P 1 2 (by decide)) hl)
   · obtain ⟨i,hi,he,_⟩:=h
     have hl:leP A (num M 4) (num M 1):=by rw [he];exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
     exact False.elim (lt_not_le A C _ _ (numLt3362 A P 1 4 (by decide)) hl)
 · intro h;exact Or.inr (Or.inl ⟨rfl,h⟩)
-- Actual physical two tag cells of genuine expanded source row.
include P in
theorem actualSourceTag3595(V:A.α→A.α→A.α)(q b e da dc oa oc count p r:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc count)→((M).bit idx p↔WholeBit3531 A P (beta E oa oc count) count q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc count) p)(hr:ltP A r count):
 V (num M 3) (A.succ (beta E oa oc r))=(if beta E da dc r=A.succ q then num M 1 else A.zero)∧
 V (num M 3) (A.succ (A.succ (beta E oa oc r)))=(if beta E da dc r=q then num M 1 else A.zero):=by
 have hl:leP A (num M 16) (rowLen3523 A P q (beta E da dc r)):=by
   unfold rowLen3523;exact add_ge_left A _ _
 have hj0:ltP A A.zero (rowLen3523 A P q (beta E da dc r)):=lt_le_trans A C _ _ _ (numLt3362 A P 0 16 (by decide)) hl
 have hj1:ltP A (num M 1) (rowLen3523 A P q (beta E da dc r)):=lt_le_trans A C _ _ _ (numLt3362 A P 1 16 (by decide)) hl
 have h0:=actualExpandedCell3587 A P V q b e da dc oa oc count p r A.zero ho hb hCode hr hj0
 have h1:=actualExpandedCell3587 A P V q b e da dc oa oc count p r (num M 1) ho hb hCode hr hj1
 rw [sourceTagBit03595 A P,(C).add0] at h0
 rw [sourceTagBit13595 A P] at h1
 have he:A.add (beta E oa oc r) (num M 1)=A.succ (beta E oa oc r):=by
   rw [numSucc2973 A P 0,(C).addS];exact congrArg A.succ ((C).add0 _)
 rw [he] at h1
 exact ⟨h0,h1⟩
#print axioms sourceTagBit03595
#print axioms sourceTagBit13595
#print axioms actualSourceTag3595
end ATG.PAResearch.Z3595
