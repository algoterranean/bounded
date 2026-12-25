import PaperIPumpingEXPtoRUN1074
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3000000

theorem power_total_run (M : Model) (HV : Satisfies M V0.Axiom) (S : SEnv M)
    (H:PowerTotal M S) : RUN M := by
  let F:=basic_facts M HV S
  intro m a D0 D1 A V h X _
  obtain ⟨E,hE⟩:=run_edge_build F HV S m h D0 D1 X
  obtain ⟨I,_,hI⟩:=comprehension_of_satisfies M HV runInitFormula (fun _=>a) S m
  obtain ⟨G,hG,_⟩:=comprehension_of_satisfies M HV .falsum (fun _=>m) S M.zero
  let ss:=push E (pairEnv G I)
  have hPower:=power_total_env M S ss H
  obtain ⟨Y,hY⟩:=code_mcvp (basic_facts M HV ss) HV ss m (suc M h) hPower
  obtain ⟨U,hL,hU⟩:=mcvp_row_projection F HV S m h Y
  refine ⟨U,projected_run F HV S V hL (fun x hx=>hI _ hx) ?_ hE hY hU⟩
  intro i x hi hx hB
  have hLt:=strict_le_trans F HV S _ _ _ (F.L1 _ _ hB) hG
  exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))

theorem EXP_implies_PHP (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (S : SEnv M)
    (H:Holds M n S ATG.PaperIPumpingPower1072.EXP) : PHP M := by
  exact run_implies_php (basic_facts M HV S) HV S (power_total_run M HV S ((ATG.PaperIPumpingPower1072.EXP_semantics _ _ _).mp H))

#print axioms power_total_run
#print axioms EXP_implies_PHP
end
end ATG.PaperIPumpingNumericCode1074
