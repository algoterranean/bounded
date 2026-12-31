import PaidChallenge3606
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 4000000

def paidCheckAtom3606 (dec:PaidTraceRep3582):OpenFormula 6:=
  .and (openSub deferredCanonMap3574 (paidBaselineAtom3590 dec))
    (.or (.eq (.var 3) z)
      (.or (.not (.eq (.var 1) z)) (.not (openSub ![.var 0,.var 3] valAtom3598))))

theorem paidCheck_exact3606 (P:Structure)(dec:PaidTraceRep3582)(E D F T a w:P.Carrier):
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidCheckAtom3606 dec))↔
    (PaidBaseM3598 P dec E D F T a∧
      (F=zeroWord3574 P∨a≠zeroWord3574 P∨¬ValM3598 P F w)):=by
  let x:=deferredEnv3574 E D F T a w
  have hb:envSub P x deferredCanonMap3574=fiveEnv3574 E D F T a:=by
    funext j;fin_cases j <;> rfl
  have hv:envSub P x (![.var 0,.var 3]:Sub 2 6)=![w,F]:=by
    funext j;fin_cases j <;> rfl
  change (Holds P x (embedOpen (openSub deferredCanonMap3574 (paidBaselineAtom3590 dec)))∧
    (F=value P z x∨ a≠value P z x∨
      ¬Holds P x (embedOpen (openSub ![.var 0,.var 3] valAtom3598))))↔_
  rw [openSub_exact,hb,openSub_exact,hv,value_zeroWord3574]
  rfl

theorem paidCheck_standard3606 (dec:PaidTraceRep3582)(E D F T a w:Nat):
    Holds standardStructure (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec))↔
      Holds standardStructure (deferredEnv3574 E D F T a w) (embedOpen (paidCheckAtom3606 dec)):=by
  rw [paid_atom_exact3582,deferred_atom_exact3574,EmitM3582,standard_value,std_canon3574,paidCheck_exact3606]
  unfold PaidBaseM3598 ValM3598
  rw [standard_open,standard_open,standard_open,paidBaseline_iff3598,valAtom_standard3598]
  have ht:CanonTimeM3582 standardStructure F T↔T=lengthCarrier T.size∧(F=0→T=0):=by
    unfold CanonTimeM3582
    rw [standard_value,oneCarrier_exact3582]
    change lengthCarrier T.size=T∧(F=0→T=0)↔_
    exact and_congr_left' ⟨Eq.symm,Eq.symm⟩
  rw [ht]
  unfold paidStdCanon3582
  change (canonBaseline3574 E D F (evalTerm dec.emit ![E,F,T]) a∧
    reducedGameActual E D ⟨F,w⟩ (evalTerm dec.emit ![E,F,T]) a)∧
    T=lengthCarrier T.size∧(F=0→T=0)↔_
  constructor
  · rintro ⟨⟨hb,hc⟩,ht0,ht1⟩
    exact ⟨⟨hb,ht0,ht1⟩,(canonical_check3606 E D F _ a w hb).mp hc⟩
  · rintro ⟨⟨hb,ht0,ht1⟩,hc⟩
    exact ⟨⟨hb,(canonical_check3606 E D F _ a w hb).mpr hc⟩,ht0,ht1⟩

theorem paidCheck_model3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)(E D F T a w:P.Carrier):
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec))↔
      PaidBaseM3598 P dec E D F T a∧
        (F=zeroWord3574 P∨a≠zeroWord3574 P∨¬ValM3598 P F w):=by
  rw [←paidCheck_exact3606]
  apply open_iff_transfer HU
  intro x
  have he:deferredEnv3574 (x 5) (x 4) (x 3) (x 2) (x 1) (x 0)=x:=by
    funext j;fin_cases j <;> rfl
  rw [←standard_open,←standard_open,←he]
  exact paidCheck_standard3606 dec _ _ _ _ _ _

#print axioms paidCheck_exact3606
#print axioms paidCheck_standard3606
#print axioms paidCheck_model3606
end
end G3510
