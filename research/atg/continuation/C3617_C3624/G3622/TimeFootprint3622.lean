import NoGuardProof3622
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

-- Same-time NO guard holds even in structures that satisfy no PV axioms.
theorem sameTime_no_model3622 (P:Structure)(dec:PaidTraceRep3582)(E D F T a:P.Carrier)
    (ha:PaidBaseM3598 P dec E D F T a)
    (hz:PaidBaseM3598 P dec E D F T (zeroWord3574 P)):
    a=zeroWord3574 P:=by
  let x:=fiveEnv3574 E D F T a
  let y:=fiveEnv3574 E D F T (zeroWord3574 P)
  obtain ⟨r,t,he⟩:=paidBaseline_shape3622 dec
  have hc:envSub P x baseZeroA3622=y:=by
    funext j;fin_cases j <;> first | rfl | exact value_zeroWord3574 P x
  have hb:Holds P x (embedOpen (paidBaselineAtom3590 dec)):=ha
  rw [he] at hb
  have h0:Holds P y (embedOpen (paidBaselineAtom3590 dec)):=hz
  rw [he] at h0
  have hraw:Holds P y (embedOpen (rawBase3622 dec)):=h0.1.2
  have hr:Holds P x (embedOpen (rawZero3622 dec)):=by
    rw [←rawZero_sub3622,openSub_exact,hc]
    exact hraw
  have hh:a=value P z x:=hb.1.1.2.1 hr
  rwa [value_zeroWord3574] at hh

-- Only the actual check-law and cross-time functionality, not the more
-- elaborate witness-fiber law, are needed for the final split.
def TimeLaws3622 (P:Structure)(dec:PaidTraceRep3582):Prop:=
  (∀x:Env P 6,Holds P x (embedOpen (checkLaw3606 dec)))∧
  (∀x:Env P 7,Holds P x (embedOpen (paidTimeUniqueLaw3590 dec)))

theorem timeLaws_true3622 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582):
    TimeLaws3622 P dec:=
  ⟨HU _ (checkLaw_standard3606 dec),HU _ (paidTimeUnique_standard3590 dec)⟩

theorem time_no3622 {P:Structure}(dec:PaidTraceRep3582)(H:TimeLaws3622 P dec)
    (E D F T T' a':P.Carrier)(h:PaidBaseM3598 P dec E D F T (zeroWord3574 P))
    (h':PaidBaseM3598 P dec E D F T' a'):
    T'=T∧a'=zeroWord3574 P:=by
  let x:Env P 7:=![a',T',zeroWord3574 P,T,F,D,E]
  have hh:=H.2 x
  unfold paidTimeUniqueLaw3590 at hh
  simp only [embedOpen,Holds,openSub_exact] at hh
  obtain ⟨ha,hb⟩:=canon_maps3574 P x
  rw [ha,hb] at hh
  have e:T=T':=hh ⟨h,h'⟩
  have hz:PaidBaseM3598 P dec E D F T' (zeroWord3574 P):=e ▸ h
  exact ⟨e.symm,sameTime_no_model3622 P dec E D F T' a' h' hz⟩

theorem time_check3622 {P:Structure}(dec:PaidTraceRep3582)(H:TimeLaws3622 P dec)(E D F T a w:P.Carrier):
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec))↔
      PaidBaseM3598 P dec E D F T a∧
        (F=zeroWord3574 P∨a≠zeroWord3574 P∨¬ValM3598 P F w):=by
  rw [←paidCheck_exact3606]
  have h:=H.1 (deferredEnv3574 E D F T a w)
  exact ⟨h.1,h.2⟩

theorem time_paid_split3622 {P:Structure}(dec:PaidTraceRep3582)(H:TimeLaws3622 P dec):
    Holds P Fin.elim0 (PaidDeferredD3582 dec)↔Holds P Fin.elim0 (PaidSplitD3606 dec):=by
  change (∃E D:P.Carrier,∀F:P.Carrier,∃T a:P.Carrier,∀w:P.Carrier,
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec)))↔
    (∃E D:P.Carrier,
      (∀F:P.Carrier,∃T a:P.Carrier,PaidBaseM3598 P dec E D F T a)∧
      (∀F T w:P.Carrier,Holds P (fiveEnv3574 E D F T w) (embedOpen (noFalseAtom3606 dec))))
  simp only [time_check3622 dec H,noFalse_exact3606]
  constructor
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_,?_⟩
    · intro F
      obtain ⟨T,a,ha⟩:=h F
      exact ⟨T,a,(ha (zeroWord3574 P)).1⟩
    · intro F T w hb
      obtain ⟨T',a,ha⟩:=h F
      have hh:=time_no3622 dec H E D F T T' a hb (ha w).1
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

#print axioms sameTime_no_model3622
#print axioms timeLaws_true3622
#print axioms time_no3622
#print axioms time_check3622
#print axioms time_paid_split3622
end
end G3510
