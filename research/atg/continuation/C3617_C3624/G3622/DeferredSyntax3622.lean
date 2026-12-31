import ComposeSyntax3622
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

-- Exact six-slot deferred syntax; its raw zero-w baseline is already a
-- conjunct of the canonical part, not a new proof assumption.
def canon6Map3622 (dec:PaidTraceRep3582):Sub 5 6:=
  ![.var 1,paidEmit6_3582 dec,.var 3,.var 4,.var 5]
def raw06Map3622 (dec:PaidTraceRep3582):Sub 6 6:=
  ![.var 1,paidEmit6_3582 dec,z,.var 3,.var 4,.var 5]
def rawW6Map3622 (dec:PaidTraceRep3582):Sub 6 6:=
  ![.var 1,paidEmit6_3582 dec,.var 0,.var 3,.var 4,.var 5]
def raw06_3622 (dec:PaidTraceRep3582):OpenFormula 6:=openSub (raw06Map3622 dec) actualReducedAtom
def rawW6_3622 (dec:PaidTraceRep3582):OpenFormula 6:=openSub (rawW6Map3622 dec) actualReducedAtom
def canonRest6_3622 (dec:PaidTraceRep3582):OpenFormula 6:=
  openSub (canon6Map3622 dec)
    (.and (.imp zeroBaseAtom3574 (.eq (.var 0) z))
      (.imp (.eq (.var 2) z) (.and (.eq (.var 1) z) (.eq (.var 0) z))))
def time6_3622:OpenFormula 6:=
  .and (.eq (oneCarrier3582 (.var 2)) (.var 2))
      (.imp (.eq (.var 3) z) (.eq (.var 2) z))
def zeroW3622:Sub 6 6:=![z,.var 1,.var 2,.var 3,.var 4,.var 5]
def liftedB6_3622 (dec:PaidTraceRep3582):OpenFormula 6:=
  openSub deferredCanonMap3574 (paidBaselineAtom3590 dec)

theorem deferred_map3622 (dec:PaidTraceRep3582):
    subComp3622 deferredCanonMap3574 (paidExpandMap3582 dec)=canon6Map3622 dec∧
    subComp3622 deferredCheckMap3574 (paidExpandMap3582 dec)=rawW6Map3622 dec∧
    subComp3622 baseMap3574 (canon6Map3622 dec)=raw06Map3622 dec:=by
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> first | rfl | exact sub_zero3622 _

theorem deferred_shape3622 (dec:PaidTraceRep3582):
    paidDeferredAtom3582 dec=
      .and (.and (.and (raw06_3622 dec) (canonRest6_3622 dec)) (rawW6_3622 dec)) time6_3622:=by
  unfold paidDeferredAtom3582 canonicalDeferredAtom3574
  simp only [openSub,open_comp3622]
  obtain ⟨hc,hw,h0⟩:=deferred_map3622 dec
  rw [hc,hw]
  unfold canonAtom3574 baseAtom3574
  simp only [openSub,open_comp3622,h0]
  try rfl

theorem zeroW_emit3622 (dec:PaidTraceRep3582):
    substTerm zeroW3622 (paidEmit6_3582 dec)=paidEmit6_3582 dec:=by
  unfold paidEmit6_3582
  rw [term_comp3622]
  congr 1;funext j;fin_cases j <;> rfl

theorem zeroW_maps3622 (dec:PaidTraceRep3582):
    subComp3622 (canon6Map3622 dec) zeroW3622=canon6Map3622 dec∧
    subComp3622 (raw06Map3622 dec) zeroW3622=raw06Map3622 dec∧
    subComp3622 (rawW6Map3622 dec) zeroW3622=raw06Map3622 dec:=by
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;>
    first | rfl | exact zeroW_emit3622 dec | exact sub_zero3622 _

theorem zeroW_time3622:openSub zeroW3622 time6_3622=time6_3622:=by
  have ho:substTerm zeroW3622 (one:Term 6)=one:=by
    change Term.app (.succ:Code 1) _=Term.app .succ _
    congr 1;funext j;exact sub_zero3622 _
  have hh:substTerm zeroW3622 (sh (.var 2) one)=sh (.var 2) one:=by
    change Term.app (.smash:Code 2) _=Term.app .smash _
    congr 1;funext j;fin_cases j <;> first | rfl | exact ho
  have hm:substTerm zeroW3622 (ms (sh (.var 2) one) one)=ms (sh (.var 2) one) one:=by
    change Term.app (.msp:Code 2) _=Term.app .msp _
    congr 1;funext j;fin_cases j <;> first | exact hh | exact ho
  unfold time6_3622 oneCarrier3582
  simp only [openSub,sub_zero3622,hm]
  rfl

theorem liftedB_shape3622 (dec:PaidTraceRep3582):
    liftedB6_3622 dec=
      .and (.and (.and (raw06_3622 dec) (canonRest6_3622 dec)) (raw06_3622 dec)) time6_3622:=by
  unfold liftedB6_3622 paidBaselineAtom3590
  change openSub deferredCanonMap3574 (openSub fromSix3622 (paidDeferredAtom3582 dec))=_
  rw [open_comp3622]
  have hm:subComp3622 fromSix3622 deferredCanonMap3574=zeroW3622:=by
    funext j;fin_cases j <;> first | rfl | exact sub_zero3622 _
  rw [hm,deferred_shape3622]
  simp only [openSub]
  rw [zeroW_time3622]
  unfold raw06_3622 rawW6_3622 canonRest6_3622
  simp only [open_comp3622]
  obtain ⟨hc,h0,hw⟩:=zeroW_maps3622 dec
  rw [hc,h0,hw]

#print axioms deferred_map3622
#print axioms deferred_shape3622
#print axioms zeroW_emit3622
#print axioms zeroW_maps3622
#print axioms zeroW_time3622
#print axioms liftedB_shape3622
end
end G3510
