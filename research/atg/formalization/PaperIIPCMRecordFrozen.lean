import PaperIIPCMRecordEnvelopeExact
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordFrozen
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHeadStep PCMRecordTapeCells PCMRecordTransition
open PCMRecordCompose PCMRecordCanonical PCMRecordMeasuredRule PCMRecordEnvelope PCMRecordEnvelopeExact ConePack

theorem hot_inj (n a b:Nat) (ha:a<n) (hb:b<n) (h:oneHot n a=oneHot n b):a=b := by
  have he:=congrArg (fun w:Word=>w.findIdx id) h
  simpa [oneHot_findIdx ha,oneHot_findIdx hb] using he

theorem measurement_eq_fields (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config)
    (hc:LocalShape k q F.length T c) (hd:LocalShape k q F.length T d)
    (he:measurementRecord k q T F c table=measurementRecord k q T F d table):
    c.state=d.state ∧ c.inputHead=d.inputHead ∧ c.workHeads=d.workHeads ∧ c.workCells=d.workCells := by
  have H (j:Nat) (hj:j<4+2*tapes k):
      measurementField q T F c table j=measurementField q T F d table j := by
    rw [←measurement_nth _ _ _ _ _ _ _ hj,he,measurement_nth _ _ _ _ _ _ _ hj]
  have hs:c.state=d.state:=hot_inj _ _ _ (by have :=hc.state;omega) (by have :=hd.state;omega) (H 1 (by omega))
  have hi:c.inputHead=d.inputHead:=hot_inj _ _ _ hc.input hd.input (H 2 (by omega))
  have hh(j:Nat) (hj:j<tapes k):c.workHeads.getD j 0=d.workHeads.getD j 0:=by
    have hh:=H (4+2*j) (by omega)
    rw [measurement_head,measurement_head] at hh
    exact hot_inj _ _ _ (hc.head _ hj) (hd.head _ hj) hh
  have hw(j:Nat) (hj:j<tapes k):c.workCells.getD j []=d.workCells.getD j []:=by
    have hw:=H (5+2*j) (by omega)
    rw [measurement_cells,measurement_cells] at hw
    exact flatTrit_injective (hc.trit _ hj) (hd.trit _ hj) hw
  refine ⟨hs,hi,?_,?_⟩
  · apply List.ext_getElem
    · rw [hc.headsLen,hd.headsLen]
    · intro j h1 h2
      have hj:j<tapes k:=by rw [←hc.headsLen];exact h1
      have H:=hh j hj
      rw [getD_eq_getElem' _ _ _ h1,getD_eq_getElem' _ _ _ h2] at H
      exact H
  · apply List.ext_getElem
    · rw [hc.cellsLen,hd.cellsLen]
    · intro j h1 h2
      have hj:j<tapes k:=by rw [←hc.cellsLen];exact h1
      have H:=hw j hj
      rw [getD_eq_getElem' _ _ _ h1,getD_eq_getElem' _ _ _ h2] at H
      exact H

theorem frozen_exact (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config)
    (hc:LocalShape k q F.length T c) (hd:LocalShape k q F.length T d):
    frozenCheck (envelope k q T F table c d)=true ↔ d=c := by
  unfold frozenCheck envelope
  rw [Bool.and_eq_true,eqW_exact,eqW_exact,
    nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  change (measurementRecord k q T F c table=measurementRecord k q T F d table ∧ c.output=d.output) ↔ _
  constructor
  · rintro ⟨h,hout⟩
    obtain ⟨hs,hi,hh,hw⟩:=measurement_eq_fields _ _ _ _ _ _ _ hc hd h
    cases c
    cases d
    simp only [Config.mk.injEq] at hs hi hh hw hout ⊢
    exact ⟨hs.symm,hi.symm,hh.symm,hw.symm,hout.symm⟩
  · intro h;subst d;exact ⟨rfl,rfl⟩

/-- Complete actual legal-machine local native step (live or frozen)
on canonical decoded rows. Physical sensor values, state rank, code
index, code row, and transition are computed/checked; no certificate
brings a claimed selected row. -/
theorem stepEnvelope_exact (k:Kind) (T:Nat) (E F:Word) (C:Code) (c d:Config)
    (hp:parseMarked k E=some C) (hc:LocalShape k C.q F.length T c)
    (hd:LocalShape k C.q F.length T d):
    stepEnvelopeCheck k (envelope k C.q T F (C.rows.map (codeRecord C.q)) c d)=true ↔
      d=step k (some C) F c := by
  unfold stepEnvelopeCheck
  have har:arity 5 (envelope k C.q T F (C.rows.map (codeRecord C.q)) c d)=true:=
    (PCMRecordCodeRow.arity_encode_exact _ _).mpr rfl
  rw [har,env_live _ _ _ _ _ _ _ hc]
  by_cases hs:c.state<C.q
  · simpa [hs] using env_live_correct _ _ _ _ _ _ _ hp hc hd hs
  · have hf:=frozen_exact k C.q T F (C.rows.map (codeRecord C.q)) c d hc hd
    simpa [hs,step] using hf

/-- The invalid-code path freezes at the original dummy rejecting state.
This theorem is local and does not itself validate table invalidity. -/
theorem stepEnvelope_terminal (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config)
    (hc:LocalShape k q F.length T c) (hd:LocalShape k q F.length T d) (hs:q≤c.state):
    stepEnvelopeCheck k (envelope k q T F table c d)=true ↔ d=c := by
  unfold stepEnvelopeCheck
  have har:arity 5 (envelope k q T F table c d)=true:=
    (PCMRecordCodeRow.arity_encode_exact _ _).mpr rfl
  rw [har,env_live _ _ _ _ _ _ _ hc]
  simpa [show ¬c.state<q by omega] using frozen_exact k q T F table c d hc hd

end ATG.PaperII.PCMRecordFrozen

#print axioms ATG.PaperII.PCMRecordFrozen.hot_inj
#print axioms ATG.PaperII.PCMRecordFrozen.measurement_eq_fields
#print axioms ATG.PaperII.PCMRecordFrozen.frozen_exact
#print axioms ATG.PaperII.PCMRecordFrozen.stepEnvelope_exact
#print axioms ATG.PaperII.PCMRecordFrozen.stepEnvelope_terminal
