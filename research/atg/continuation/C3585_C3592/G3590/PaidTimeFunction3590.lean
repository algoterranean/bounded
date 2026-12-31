import FormedPaidTrace3590
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 3000000

-- Paid canonical baseline: w=0 in the exact new deferred matrix.
-- Context [a,T,F,D,E], then [w,a,T,F,D,E] in the deferred matrix.
def paidBaselineAtom3590 (dec:PaidTraceRep3582):OpenFormula 5:=
  openSub ![z,.var 0,.var 1,.var 2,.var 3,.var 4] (paidDeferredAtom3582 dec)

theorem paidBaseline_standard3590 (dec:PaidTraceRep3582)(E D F T a:Nat)
    (h:standardEval (fiveEnv3574 E D F T a) (paidBaselineAtom3590 dec)):
    paidStdCanon3582 dec E D F T a:=by
  let x:=fiveEnv3574 E D F T a
  have h0:= (standard_open _ _).mpr h
  unfold paidBaselineAtom3590 at h0
  rw [openSub_exact] at h0
  have he:envSub standardStructure x (![z,.var 0,.var 1,.var 2,.var 3,.var 4]:Sub 6 5)=
      deferredEnv3574 E D F T a (0:Nat):=by
    funext j;fin_cases j <;> rfl
  rw [he,paid_atom_exact3582,deferred_atom_exact3574] at h0
  obtain ⟨⟨hc,_⟩,hn⟩:=h0
  rw [EmitM3582,standard_value] at hc
  have hcarry:(lengthCarrier T.size)=T:=by
    have ht:=hn.1
    rw [standard_value,oneCarrier_exact3582] at ht
    exact ht
  exact ⟨(std_canon3574 _ _ _ _ _).mp hc,hcarry.symm,hn.2⟩

-- Two canonical paid successful baseline replies for the same E,D,F
-- have the same entire T carrier, not just its numeric magnitude.
def paidTimeUniqueLaw3590 (dec:PaidTraceRep3582):OpenFormula 7:=
  .imp (.and (openSub canonMapA3574 (paidBaselineAtom3590 dec))
             (openSub canonMapB3574 (paidBaselineAtom3590 dec)))
    (.eq (.var 3) (.var 1))

theorem paidTimeUnique_standard3590 (dec:PaidTraceRep3582)(x:Args 7):
    standardEval x (paidTimeUniqueLaw3590 dec):=by
  rw [←standard_open]
  unfold paidTimeUniqueLaw3590
  simp only [embedOpen,Holds,openSub_exact]
  obtain ⟨ha,hb⟩:=canon_maps3574 standardStructure x
  rw [ha,hb]
  intro h
  exact paid_time_unique3582 dec _ _ _ _ _ _ _
    (paidBaseline_standard3590 dec _ _ _ _ _ ((standard_open _ _).mp h.1))
    (paidBaseline_standard3590 dec _ _ _ _ _ ((standard_open _ _).mp h.2))

theorem paidTimeUnique_model3590 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (E D F T a T' a':P.Carrier)
    (h:Holds P (fiveEnv3574 E D F T a) (embedOpen (paidBaselineAtom3590 dec)))
    (h':Holds P (fiveEnv3574 E D F T' a') (embedOpen (paidBaselineAtom3590 dec))):T=T':=by
  let x:Env P 7:=![a',T',a,T,F,D,E]
  have hh:=HU (paidTimeUniqueLaw3590 dec) (paidTimeUnique_standard3590 dec) x
  unfold paidTimeUniqueLaw3590 at hh
  simp only [embedOpen,Holds,openSub_exact] at hh
  obtain ⟨ha,hb⟩:=canon_maps3574 P x
  rw [ha,hb] at hh
  exact hh ⟨h,h'⟩

theorem actual_paid_functional3590:
    ∃dec:PaidTraceRep3582,∀P:Structure,UOpen P→∀E D F T a T' a':P.Carrier,
      Holds P (fiveEnv3574 E D F T a) (embedOpen (paidBaselineAtom3590 dec))→
      Holds P (fiveEnv3574 E D F T' a') (embedOpen (paidBaselineAtom3590 dec))→T=T':=by
  obtain ⟨dec⟩:=actualPaidTraceRep3590
  exact ⟨dec,fun _ hu=>paidTimeUnique_model3590 hu dec⟩

#print axioms paidBaseline_standard3590
#print axioms paidTimeUnique_standard3590
#print axioms paidTimeUnique_model3590
#print axioms actual_paid_functional3590
end
end G3510
