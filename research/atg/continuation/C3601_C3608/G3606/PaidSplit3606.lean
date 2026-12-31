import PaidCheckModel3606
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.PaperII.BinarySharpSAT1071
open ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 3000000

-- Under any UOpen model, genuine baseline totality and exclusion of a
-- witnessed false NO compose to the exact old ordinary decision statement.
theorem split_semantics3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582):
    Holds P Fin.elim0 BinaryTDec↔
      ∃E D:P.Carrier,
        (∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a)∧
        (∀F T w:P.Carrier,PaidBaseM3598 P dec E D F T (zeroWord3574 P)→
          F=zeroWord3574 P∨¬ValM3598 P F w):=by
  rw [←paid_deferred_equiv3582 HU dec]
  change (∃E D:P.Carrier,∀F:P.Carrier,∃T a:P.Carrier,∀w:P.Carrier,
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec)))↔_
  simp only [paidCheck_model3606 HU]
  constructor
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_,?_⟩
    · intro F
      obtain ⟨T,a,ha⟩:=h F
      exact ⟨T,a,(ha (zeroWord3574 P)).1⟩
    · intro F T w hb
      obtain ⟨T',a,ha⟩:=h F
      have hh: T'=T∧a=zeroWord3574 P:=(paid_no_unique3598 HU dec E D F T T' a hb).mp (ha w).1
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

-- Exact five-slot open literal false-NO test with [w,T,F,D,E].
def noFalseAtom3606 (dec:PaidTraceRep3582):OpenFormula 5:=
  .imp (openSub ![z,.var 1,.var 2,.var 3,.var 4] (paidBaselineAtom3590 dec))
    (.or (.eq (.var 2) z) (.not (openSub ![.var 0,.var 2] valAtom3598)))

def PaidSplitD3606 (dec:PaidTraceRep3582):Form 0:=
  .some (.some (.and
    (.all (.some (.some (embedOpen (paidBaselineAtom3590 dec)))))
    (.all (.all (.all (embedOpen (noFalseAtom3606 dec)))))))

theorem noFalse_exact3606 (P:Structure)(dec:PaidTraceRep3582)(E D F T w:P.Carrier):
    Holds P (fiveEnv3574 E D F T w) (embedOpen (noFalseAtom3606 dec))↔
      (PaidBaseM3598 P dec E D F T (zeroWord3574 P)→F=zeroWord3574 P∨¬ValM3598 P F w):=by
  let x:=fiveEnv3574 E D F T w
  have hb:envSub P x (![z,.var 1,.var 2,.var 3,.var 4]:Sub 5 5)=
      fiveEnv3574 E D F T (zeroWord3574 P):=by
    funext i;fin_cases i <;> first | rfl | exact value_zeroWord3574 P x
  have hv:envSub P x (![.var 0,.var 2]:Sub 2 5)=![w,F]:=by
    funext i;fin_cases i <;> rfl
  change (Holds P x (embedOpen (openSub ![z,.var 1,.var 2,.var 3,.var 4] (paidBaselineAtom3590 dec)))→
    F=value P z x∨¬Holds P x (embedOpen (openSub ![.var 0,.var 2] valAtom3598)))↔_
  rw [openSub_exact,hb,openSub_exact,hv,value_zeroWord3574]
  rfl

theorem paidSplit_equiv3606 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582):
    Holds P Fin.elim0 (PaidSplitD3606 dec)↔Holds P Fin.elim0 BinaryTDec:=by
  rw [split_semantics3606 HU dec]
  change (∃E D:P.Carrier,
    (∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a)∧
    (∀F T w:P.Carrier,Holds P (fiveEnv3574 E D F T w) (embedOpen (noFalseAtom3606 dec))))↔_
  simp only [noFalse_exact3606]

theorem actual_paid_split3606:
    ∃dec:PaidTraceRep3582,∀P:Structure,UOpen P→
      (Holds P Fin.elim0 (PaidSplitD3606 dec)↔Holds P Fin.elim0 BinaryTDec):=by
  obtain ⟨dec⟩:=actualPaidTraceRep3590
  exact ⟨dec,fun _ hu=>paidSplit_equiv3606 hu dec⟩

#print axioms split_semantics3606
#print axioms noFalse_exact3606
#print axioms paidSplit_equiv3606
#print axioms actual_paid_split3606
end
end G3510
