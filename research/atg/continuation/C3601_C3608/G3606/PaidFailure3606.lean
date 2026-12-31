import PaidSplit3606
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.PaperII.BinarySharpSAT1071
open ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 3000000

def NoBase3606 (P:Structure)(dec:PaidTraceRep3582)(E D F:P.Carrier):Prop:=
  ∀T a:P.Carrier,¬PaidBaseM3598 P dec E D F T a
def FalseNO3606 (P:Structure)(dec:PaidTraceRep3582)(E D F T w:P.Carrier):Prop:=
  PaidBaseM3598 P dec E D F T (zeroWord3574 P) ∧ F≠zeroWord3574 P ∧ ValM3598 P F w

-- Actual open false NO certificate (including the physically unary elapsed).
def falseNOAtom3606 (dec:PaidTraceRep3582):OpenFormula 5:=
  .and (openSub ![z,.var 1,.var 2,.var 3,.var 4] (paidBaselineAtom3590 dec))
    (.and (.not (.eq (.var 2) z)) (openSub ![.var 0,.var 2] valAtom3598))

theorem falseNO_exact3606 (P:Structure)(dec:PaidTraceRep3582)(E D F T w:P.Carrier):
    Holds P (fiveEnv3574 E D F T w) (embedOpen (falseNOAtom3606 dec))↔
      FalseNO3606 P dec E D F T w:=by
  let x:=fiveEnv3574 E D F T w
  have hb:envSub P x (![z,.var 1,.var 2,.var 3,.var 4]:Sub 5 5)=
      fiveEnv3574 E D F T (zeroWord3574 P):=by
    funext i;fin_cases i <;> first | rfl | exact value_zeroWord3574 P x
  have hv:envSub P x (![.var 0,.var 2]:Sub 2 5)=![w,F]:=by
    funext i;fin_cases i <;> rfl
  change (Holds P x (embedOpen (openSub ![z,.var 1,.var 2,.var 3,.var 4] (paidBaselineAtom3590 dec)))∧
    F≠value P z x∧Holds P x (embedOpen (openSub ![.var 0,.var 2] valAtom3598)))↔_
  rw [openSub_exact,hb,openSub_exact,hv,value_zeroWord3574]
  rfl

theorem negD_failure3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582):
    (¬Holds P Fin.elim0 BinaryTDec)↔∀E D:P.Carrier,
      (∃F:P.Carrier,NoBase3606 P dec E D F)∨
        (∃F T w:P.Carrier,FalseNO3606 P dec E D F T w):=by
  classical
  rw [split_semantics3606 HU dec]
  push_neg
  constructor
  · intro h E D
    by_cases ht:∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a
    · exact Or.inr (h E D ht)
    · left
      push_neg at ht
      exact ht
  · intro h E D ht
    rcases h E D with ⟨F,hF⟩|hF
    · obtain ⟨T,a,ha⟩:=ht F
      exact (hF T a ha).elim
    · exact hF

theorem total_baseline_failure3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (h:¬Holds P Fin.elim0 BinaryTDec)(E D:P.Carrier)
    (ht:∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a):
    ∃F T w:P.Carrier,FalseNO3606 P dec E D F T w:=by
  rcases (negD_failure3606 HU dec).mp h E D with ⟨F,hF⟩|hF
  · obtain ⟨T,a,ha⟩:=ht F
    exact (hF T a ha).elim
  · exact hF

-- A supplied valid false-NO certificate cannot be repaired by any
-- alternative elapsed carrier or alternative teacher assignment at same F.
theorem certified_falseNO3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)
    (E D F T w:P.Carrier)(h:FalseNO3606 P dec E D F T w)
    (T' a':P.Carrier):
    ¬Holds P (deferredEnv3574 E D F T' a' w) (embedOpen (paidDeferredAtom3582 dec)):=by
  intro h'
  obtain ⟨hB,hC⟩:=(paidCheck_model3606 HU dec E D F T' a' w).mp h'
  have ha: a'=zeroWord3574 P:=
    ((paid_no_unique3598 HU dec E D F T T' a' h.1).mp hB).2
  rcases hC with hf|hn|hv
  · exact h.2.1 hf
  · exact hn ha
  · exact hv h.2.2

#print axioms falseNO_exact3606
#print axioms negD_failure3606
#print axioms total_baseline_failure3606
#print axioms certified_falseNO3606
end
end G3510
