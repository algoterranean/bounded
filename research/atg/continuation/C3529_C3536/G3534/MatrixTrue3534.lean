import RecordTrue3534

namespace G3510
open G3446 G3470 G3478 G3494 G3462 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

-- Actual signed challenge equivalence in the arbitrary true-open model:
-- V0 and the entire terminal sign consistency now derived from HU alone.
theorem true_open_signed_D {P:Structure}(HU:UOpen P)(H:SmallFacts P)
    (h:SignedI (lenModel P H)):OrdinaryTDecI (lenModel P H):=by
  let M:=lenModel P H
  let HV:=canonical_V0 HU H
  obtain ⟨E,d,hd,hE,h⟩:=h
  refine ⟨E,d,hd,hE,?_⟩
  intro F hF
  have hs:=local_signU (α:=M.Str) (actualVal M F)
    (fun w=>M.le (M.length w) (suc M (M.length F)))
    (ClockedTerminalI M true E F d) (ClockedTerminalI M false E F d)
    (fun w hw=>val_width M HV F w _ hw)
    (h F hF) ⟨F,le_suc (basic_facts M HV (fun _=>F)) _ _ (le_refl (basic_facts M HV (fun _=>F)) _)⟩
    (fun hy hn=>(by decide : true≠false) (true_open_clocked_sign HU H true false E F d d hy hn))
  change (ClockedTerminalI M true E F d ∧ (∃a,actualVal M F a))∨
    (ClockedTerminalI M false E F d∧¬∃a,actualVal M F a)
  classical
  by_cases hex:∃a,actualVal M F a
  · exact Or.inl ⟨hs.1.mpr hex,hex⟩
  · exact Or.inr ⟨hs.2.mpr hex,hex⟩

theorem true_open_matrix_equiv {P:Structure}(HU:UOpen P):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryMatrixD↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  let H:=UOpen_smallFacts HU
  let B:=lenBridge P H
  let HV:=canonical_V0 HU H
  unfold BinaryMatrixD BinaryTDec closed
  rw [compile_exact B,compile_exact B,matrix_D_exact _ HV,OrdinaryTDecFormula_sem _ HV]
  exact ⟨true_open_signed_D HU H,D_signed _⟩

theorem true_open_signed_equiv {P:Structure}(HU:UOpen P):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinarySigned↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  let H:=UOpen_smallFacts HU
  let B:=lenBridge P H
  let HV:=canonical_V0 HU H
  unfold BinarySigned BinaryTDec closed
  rw [compile_exact B,compile_exact B,signed_formula_exact _ HV,OrdinaryTDecFormula_sem _ HV]
  exact ⟨true_open_signed_D HU H,D_signed _⟩

theorem closed_true_matrix_equiv {P:Structure}(HU:ClosedOpenTruth P):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryMatrixD↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=
  true_open_matrix_equiv ((closed_open_iff P).mp HU)

#print axioms true_open_signed_D
#print axioms true_open_matrix_equiv
#print axioms true_open_signed_equiv
#print axioms closed_true_matrix_equiv
end
end G3510
