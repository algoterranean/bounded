import PaidSplit3606
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 3000000

-- Precisely two universal-open laws suffice for the FINAL transport from
-- actual paid deferred D to split D; no generic all-true theory is needed
-- for this last logical step.  Prior original-to-paid transport is separate.
def checkLaw3606 (dec:PaidTraceRep3582):OpenFormula 6:=
  iffF (paidDeferredAtom3582 dec) (paidCheckAtom3606 dec)

def LocalLaws3606 (P:Structure)(dec:PaidTraceRep3582):Prop:=
  (∀x:Env P 6,Holds P x (embedOpen (checkLaw3606 dec)))∧
  (∀x:Env P 7,Holds P x (embedOpen (fiberLaw3598 dec)))

theorem checkLaw_standard3606 (dec:PaidTraceRep3582)(x:Args 6):
    standardEval x (checkLaw3606 dec):=by
  have he:deferredEnv3574 (x 5) (x 4) (x 3) (x 2) (x 1) (x 0)=x:=by
    funext j;fin_cases j <;> rfl
  have hh:=paidCheck_standard3606 dec (x 5) (x 4) (x 3) (x 2) (x 1) (x 0)
  rw [he,standard_open,standard_open] at hh
  exact ⟨hh.mp,hh.mpr⟩

theorem localLaws_true3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582):
    LocalLaws3606 P dec:=
  ⟨HU _ (checkLaw_standard3606 dec),HU _ (fiberLaw_standard3598 dec)⟩

theorem local_check3606 {P:Structure}(dec:PaidTraceRep3582)(H:LocalLaws3606 P dec)(E D F T a w:P.Carrier):
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec))↔
      PaidBaseM3598 P dec E D F T a∧
        (F=zeroWord3574 P∨a≠zeroWord3574 P∨¬ValM3598 P F w):=by
  rw [←paidCheck_exact3606]
  have h:=H.1 (deferredEnv3574 E D F T a w)
  exact ⟨h.1,h.2⟩

theorem local_no3606 {P:Structure}(dec:PaidTraceRep3582)(H:LocalLaws3606 P dec)
    (E D F T T' a':P.Carrier)(h:PaidBaseM3598 P dec E D F T (zeroWord3574 P)):
    PaidBaseM3598 P dec E D F T' a'↔T'=T∧a'=zeroWord3574 P:=by
  let x:Env P 7:=![a',T',zeroWord3574 P,T,F,D,E]
  have hh:PaidBaseM3598 P dec E D F T' a'↔
    T'=T∧((zeroWord3574 P=zeroWord3574 P∧a'=zeroWord3574 P)∨
     (zeroWord3574 P≠zeroWord3574 P∧ValM3598 P F a')):=
    (fiberLaw_exact3598 P dec x).mp (H.2 x) h
  simpa using hh

theorem local_paid_split3606 {P:Structure}(dec:PaidTraceRep3582)(H:LocalLaws3606 P dec):
    Holds P Fin.elim0 (PaidDeferredD3582 dec)↔Holds P Fin.elim0 (PaidSplitD3606 dec):=by
  change (∃E D:P.Carrier,∀F:P.Carrier,∃T a:P.Carrier,∀w:P.Carrier,
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec)))↔
    (∃E D:P.Carrier,
      (∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a)∧
      (∀F T w:P.Carrier,Holds P (fiveEnv3574 E D F T w) (embedOpen (noFalseAtom3606 dec))))
  simp only [local_check3606 dec H,noFalse_exact3606]
  constructor
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_,?_⟩
    · intro F
      obtain ⟨T,a,ha⟩:=h F
      exact ⟨T,a,(ha (zeroWord3574 P)).1⟩
    · intro F T w hb
      obtain ⟨T',a,ha⟩:=h F
      have hh:= (local_no3606 dec H E D F T T' a hb).mp (ha w).1
      rcases (ha w).2 with hf|hn|hn
      · exact Or.inl hf
      · exact (hn hh.2).elim
      · exact Or.inr hn
  · rintro ⟨E,D,hb,hn⟩
    refine ⟨E,D,?_⟩
    intro F
    obtain ⟨T,a,h⟩:=hb F
    refine ⟨T,a,fun w=>⟨h,?_⟩⟩
    by_cases ha:a=zeroWord3574 P
    · have hh:=hn F T w (ha ▸ h)
      exact hh.elim Or.inl (fun hw=>Or.inr (Or.inr hw))
    · exact Or.inr (Or.inl ha)

#print axioms checkLaw_standard3606
#print axioms localLaws_true3606
#print axioms local_check3606
#print axioms local_no3606
#print axioms local_paid_split3606
end
end G3510
