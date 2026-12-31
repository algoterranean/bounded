import PhysicalLayout3603
import SearchCode3407
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
noncomputable def tagHi3603(q z:A.α):Nat:=if z=A.succ q then 1 else 0
noncomputable def tagLo3603(q z:A.α):Nat:=if z=q then 1 else 0
noncomputable def actionHi3603(q b e r:A.α)(j:Nat):Nat:=if (M).bit (sAction M q b r (num M j)) e then 1 else 0
noncomputable def actionLo3603(q b e r:A.α)(j:Nat):Nat:=if (M).bit (sc M (sAction M q b r (num M j))) e then 1 else 0
include P in
theorem pairPosNumMul3603(base:A.α)(j:Nat):
 pairPos3587 A base (num M j)=A.add base (num M (2*j)):=by
 unfold pairPos3587
 rw [show 2*j=j+j by omega,numAdd2973 A P]
include P in
theorem rawActionAddr3603(q b r:A.α)(j:Nat):
 A.add (A.add (sCodeRow M q b r) b) (num M (2*j))=sAction M q b r (num M j):=by
 unfold sAction
 rw [numMul2981 A P 2 j,add_assoc A C];rfl
include P in
theorem rawActionLowAddr3603(q b r:A.α)(j:Nat):
 A.add (A.add (sCodeRow M q b r) b) (num M (2*j+1))=sc M (sAction M q b r (num M j)):=by
 rw [numSucc2973 A P (2*j),(C).addS,rawActionAddr3603 A P,scEq3005 A P]

-- Complete real physical expanded-source row layout, including actual
-- legal ternary action values from original historical static code.
include P in
theorem actualSkipLayout3603(V:A.α→A.α→A.α)(q b e R da dc oa oc p r:A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hr:ltP A r (A.mul q (num M 36))):
 SkipRowLayout3587 A P V (A.succ (beta E oa oc r)) (unaryDest3531 A q (beta E da dc r))
  (tagHi3603 A q (beta E da dc r)) (tagLo3603 A q (beta E da dc r)) (actionHi3603 A P q b e r) (actionLo3603 A P q b e r):=by
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let o:=beta E oa oc r
 let count:=A.mul q (num M 36)
 obtain ⟨h0,h1⟩:=actualSourceTag3595 A P V q b e da dc oa oc count p r ho hb hCode hr
 obtain ⟨hRun,hTerm1,hTerm0⟩:=physicalUnaryLayout3603 A P V q b e da dc oa oc count p r ho hb hCode hr
 have hu:tagHi3603 A q z<2:=by unfold tagHi3603;split <;> decide
 have hv:tagLo3603 A q z<2:=by unfold tagLo3603;split <;> decide
 have hval:2*tagHi3603 A q z+tagLo3603 A q z≤2:=by
   unfold tagHi3603 tagLo3603
   have hn:A.succ q≠q:=fun he=>lt_irrefl A C _ (he ▸ lt_self_succ A C _)
   by_cases he:z=A.succ q
   · rw [he];simp [hn]
   · simp [he];split <;> decide
 have huBit:V (num M 3) (A.succ o)=num M (tagHi3603 A q z):=by
   change V (num M 3) (A.succ o)=(num M (if z=A.succ q then 1 else 0))
   change V (num M 3) (A.succ o)=(if z=A.succ q then num M 1 else A.zero) at h0
   by_cases he:z=A.succ q <;> simpa [he] using h0
 have hvBit:V (num M 3) (A.succ (A.succ o))=num M (tagLo3603 A q z):=by
   change V (num M 3) (A.succ (A.succ o))=(num M (if z=q then 1 else 0))
   change V (num M 3) (A.succ (A.succ o))=(if z=q then num M 1 else A.zero) at h1
   by_cases he:z=q <;> simpa [he] using h1
 refine ⟨hu,hv,hval,huBit,hvBit,hRun,hTerm1,hTerm0,?_⟩
 intro j hj
 have hj6:ltP A (num M j) (num M 6):=numLt3362 A P j 6 (by omega)
 have hlegal:=hRows.2 r hr (num M j) hj6
 have hj0:ltP A (num M (2*j)) (num M 12):=numLt3362 A P _ _ (by omega)
 have hj1:ltP A (num M (2*j+1)) (num M 12):=numLt3362 A P _ _ (by omega)
 have h0:=physicalActionLayout3603 A P V q b e da dc oa oc count p r (num M (2*j)) ho hb hCode hr hj0
 have h1:=physicalActionLayout3603 A P V q b e da dc oa oc count p r (num M (2*j+1)) ho hb hCode hr hj1
 rw [←pairPosNumMul3603 A P,rawActionAddr3603 A P] at h0
 rw [numSucc2973 A P (2*j),(C).addS,←pairPosNumMul3603 A P] at h1
 have haddr: A.add (A.add (sCodeRow M q b r) b) (A.succ (num M (2*j)))=sc M (sAction M q b r (num M j)):=by rw [(C).addS,rawActionAddr3603 A P,scEq3005 A P]
 rw [haddr] at h1
 have h0':V (num M 3) (pairPos3587 A (actionBase3587 A (A.succ o) d) (num M j))=num M (actionHi3603 A P q b e r j):=by
   by_cases he:(M).bit (sAction M q b r (num M j)) e <;> simpa [actionHi3603,he] using h0
 have h1':V (num M 3) (A.succ (pairPos3587 A (actionBase3587 A (A.succ o) d) (num M j)))=num M (actionLo3603 A P q b e r j):=by
   by_cases he:(M).bit (sc M (sAction M q b r (num M j))) e <;> simpa [actionLo3603,he] using h1
 refine ⟨?_,?_,?_,h0',h1'⟩
 · unfold actionHi3603;split <;> decide
 · unfold actionLo3603;split <;> decide
 · unfold actionHi3603 actionLo3603
   by_cases he:(M).bit (sAction M q b r (num M j)) e
   · have hf:¬(M).bit (sc M (sAction M q b r (num M j))) e:=fun hh=>hlegal ⟨he,hh⟩
     simp [he,hf]
   · simp [he];split <;> decide
#print axioms pairPosNumMul3603
#print axioms rawActionAddr3603
#print axioms rawActionLowAddr3603
#print axioms actualSkipLayout3603
end ATG.PAResearch.Z3603
