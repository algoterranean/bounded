import PaidFiber3598
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 3000000

def PaidBaseM3598 (P:Structure)(dec:PaidTraceRep3582)(E D F T a:P.Carrier):Prop:=
  Holds P (fiveEnv3574 E D F T a) (embedOpen (paidBaselineAtom3590 dec))
def ValM3598 (P:Structure)(F a:P.Carrier):Prop:=
  Holds P ![a,F] (embedOpen valAtom3598)

def fiberLaw3598 (dec:PaidTraceRep3582):OpenFormula 7:=
  .imp (openSub canonMapA3574 (paidBaselineAtom3590 dec))
    (iffF (openSub canonMapB3574 (paidBaselineAtom3590 dec))
      (.and (.eq (.var 1) (.var 3))
        (.or (.and (.eq (.var 2) z) (.eq (.var 0) z))
          (.and (.not (.eq (.var 2) z)) (openSub ![.var 0,.var 4] valAtom3598)))))

theorem fiberLaw_exact3598 (P:Structure)(dec:PaidTraceRep3582)(x:Env P 7):
    Holds P x (embedOpen (fiberLaw3598 dec))↔
      (PaidBaseM3598 P dec (x 6) (x 5) (x 4) (x 3) (x 2)→
       (PaidBaseM3598 P dec (x 6) (x 5) (x 4) (x 1) (x 0)↔
        x 1=x 3∧((x 2=zeroWord3574 P∧x 0=zeroWord3574 P)∨
          (x 2≠zeroWord3574 P∧ValM3598 P (x 4) (x 0))))) :=by
  unfold fiberLaw3598 iffF PaidBaseM3598 ValM3598
  simp only [embedOpen,Holds,openSub_exact,value_zeroWord3574]
  obtain ⟨ha,hb⟩:=canon_maps3574 P x
  rw [ha,hb]
  have hv:envSub P x (![.var 0,.var 4]:Sub 2 7)=![x 0,x 4]:=by
    funext j;fin_cases j <;> rfl
  rw [hv]
  tauto

theorem fiberLaw_standard3598 (dec:PaidTraceRep3582)(x:Args 7):
    standardEval x (fiberLaw3598 dec):=by
  rw [←standard_open,fiberLaw_exact3598]
  unfold PaidBaseM3598 ValM3598
  rw [standard_open,standard_open,standard_open,paidBaseline_iff3598,paidBaseline_iff3598,valAtom_standard3598]
  exact paidFiber_standard3598 dec (x 6) (x 5) (x 4) (x 3) (x 2) (x 1) (x 0)

theorem paidFiber_model3598 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (E D F T a T' a':P.Carrier)(h:PaidBaseM3598 P dec E D F T a):
    PaidBaseM3598 P dec E D F T' a'↔T'=T∧
      ((a=zeroWord3574 P∧a'=zeroWord3574 P)∨
       (a≠zeroWord3574 P∧ValM3598 P F a')):=by
  let x:Env P 7:=![a',T',a,T,F,D,E]
  exact (fiberLaw_exact3598 P dec x).mp (HU _ (fiberLaw_standard3598 dec) x) h

theorem paid_no_unique3598 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (E D F T T' a':P.Carrier)
    (h:PaidBaseM3598 P dec E D F T (zeroWord3574 P)):
    PaidBaseM3598 P dec E D F T' a'↔T'=T∧a'=zeroWord3574 P:=by
  rw [paidFiber_model3598 HU dec _ _ _ _ _ _ _ h]
  simp

theorem paid_yes_fiber3598 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (E D F T a T' a':P.Carrier)(h:PaidBaseM3598 P dec E D F T a)
    (ha:a≠zeroWord3574 P):
    PaidBaseM3598 P dec E D F T' a'↔T'=T∧ValM3598 P F a':=by
  rw [paidFiber_model3598 HU dec _ _ _ _ _ _ _ h]
  simp [ha]

#print axioms fiberLaw_exact3598
#print axioms fiberLaw_standard3598
#print axioms paidFiber_model3598
#print axioms paid_no_unique3598
#print axioms paid_yes_fiber3598
end
end G3510
