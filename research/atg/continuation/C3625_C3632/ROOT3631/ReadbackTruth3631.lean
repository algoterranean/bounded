import TimeReadback3631
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
open G3494 G3478 ATG.TwoSorted ATG.StandardV0
open PaperI.Native PaperI.TerminalFormula PaperI.StandardClocked
open ATG.PaperII.CanonicalRecords (traceWord traceWord_valid)
open ATG.PaperII ATG.PaperII.PCMKernelClosure
noncomputable section
set_option maxHeartbeats 3500000

-- The actual horizon field uses only E,F,Z, not D, challenge or assignment.
theorem horizon_irrel3631 (E D F Z a:Nat):
    horizon3574 E D F Z a=horizon3574 E 0 F Z 0:=by
  unfold horizon3574 horizonTerm3582
  rw [oneCarrier_exact3582,oneCarrier_exact3582]
  congr 1
  rw [TT6,shortCarrier_exact,shortCarrier_exact,t6,eval_subst_std,eval_subst_std]
  congr 2
  funext j;fin_cases j
  · change evalTerm q6 _ = evalTerm q6 _
    unfold q6
    rw [eval_subst_std,eval_subst_std]
    rfl
  · change evalTerm b6 _ = evalTerm b6 _
    unfold b6
    rw [eval_subst_std,eval_subst_std]
    rfl
  · change evalTerm n6 _ = evalTerm n6 _
    unfold n6
    rw [eval_subst_std,eval_subst_std]
    rfl
  · rfl

theorem readTime_standard3631 (E F Z:Nat):
    evalTerm readTime3631 ![Z,F,E]=horizon3574 E 0 F Z 0:=by
  unfold readTime3631 horizon3574
  rw [eval_subst_std]
  congr 1
  funext j;fin_cases j <;> rfl

theorem readAt5_standard3631 (dec:PaidTraceRep3582)(E D F T a:Nat):
    evalTerm (readAt5_3631 dec) (fiveEnv3574 E D F T a)=
      horizon3574 E D F (evalTerm dec.emit ![E,F,T]) a:=by
  unfold readAt5_3631
  rw [eval_subst_std]
  have he:(fun j=>evalTerm ((![rawEmit5_3622 dec,.var 2,.var 4]:Sub 3 5) j) (fiveEnv3574 E D F T a)) =
      ![evalTerm dec.emit ![E,F,T],F,E]:=by
    funext j;fin_cases j <;> first | rfl | (
      change evalTerm (rawEmit5_3622 dec) _=_
      unfold rawEmit5_3622
      rw [eval_subst_std];congr 1;funext i;fin_cases i <;> rfl)
  rw [he,readTime_standard3631,←horizon_irrel3631 E D F _ a]

theorem readback_standard3631 (dec:PaidTraceRep3582)(E D F T a:Nat)
    (hb:paidStdCanon3582 dec E D F T a):
    horizon3574 E D F (evalTerm dec.emit ![E,F,T]) a=T:=by
  by_cases hf:F=0
  · subst F
    rw [hb.2.2 rfl,dec.empty,horizon_empty3582]
  · let Z:=evalTerm dec.emit ![E,F,T]
    let l:=leadActual E D
    let c:Challenge:=⟨F,0⟩
    let r:=replyActual l c Z a
    have hv:∃v:Bool,actualTerminal l c r v:=by
      rcases canonical_baseline_signed3574 E D F Z a hf hb.1 with hy|hn
      · exact ⟨true,hy.1⟩
      · exact ⟨false,hn.1⟩
    obtain ⟨v,hv⟩:=hv
    obtain ⟨C,raw,hp,hF,hZ⟩:=terminal_word_exact3582 _ _ _ _ hv
    change parseMarked .decision E.bits=some C at hp
    change F.bits=mark raw at hF
    change Z.bits=traceWord C raw r.T.size at hZ
    have he:=dec.physical E F T C raw hp hF
    change Z.bits=traceWord C raw T.size at he
    have hh:=congrArg List.length (hZ.symm.trans he)
    have hc:=FairProducer.parsed_legal _ _ hp
    rw [canonical_trace_length3582 _ _ _ hc,canonical_trace_length3582 _ _ _ hc] at hh
    have ht:=traceLen_inj _ _ hh
    rw [horizon_eq3582]
    change lengthCarrier r.T.size=T
    rw [ht]
    exact hb.2.1.symm

theorem readbackLaw_standard3631 (dec:PaidTraceRep3582)(x:Args 5):
    standardEval x (readbackLaw3631 dec):=by
  unfold readbackLaw3631
  change standardEval x (paidBaselineAtom3590 dec)→evalTerm (readAt5_3631 dec) x=x 1
  intro h
  have hx:fiveEnv3574 (x 4) (x 3) (x 2) (x 1) (x 0)=x:=by
    funext j;fin_cases j <;> rfl
  have hb:=paidBaseline_standard3590 dec (x 4) (x 3) (x 2) (x 1) (x 0) (by rw [hx];exact h)
  rw [←hx,readAt5_standard3631,readback_standard3631 dec _ _ _ _ _ hb]
  rfl

#print axioms horizon_irrel3631
#print axioms readAt5_standard3631
#print axioms readback_standard3631
#print axioms readbackLaw_standard3631
end
end G3510
