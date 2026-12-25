import PNP.Intuitionistic.SATChecker
import PNP.Intuitionistic.SATSeparation
import PNP.Intuitionistic.MachineComplexity

/-! Closed negative-consistency and nonprovability theorems for the concrete
constructive SAT sentence over the full positive IS^1_2 presentation.
Two-sided independence below assumes standard truth of that exact sentence.
Identifying this hypothesis with standard P != NP needs the separate
CNF/complexity correspondence; it is not supplied by these theorems. -/
namespace PNP.Intuitionistic.SATArithmetic.SATIndependence

theorem negative_consistency : ¬ IS12 [sentence.neg] Formula.bot :=
  is12_consistency_of_exponential_solver SATChecker.solverCode 24 SATChecker.solver

theorem double_neg_unprovable : ¬ IS12 [] sentence.neg.neg :=
  is12_double_neg_unprovable_of_exponential_solver SATChecker.solverCode 24 SATChecker.solver

theorem sentence_unprovable : ¬ IS12 [] sentence := by
  intro d
  apply no_realizer_of_clock (fun _ => 0) SATChecker.solverCode 24 (SATChecker.solver.shortCorrect (fun _ => 0))
  exact is12_sound (fun _ => 0) [] sentence (by simp) d

theorem conditional_consistency (ρ : NEnv) (hS : sentence.truth ρ) :
    (¬ IS12 [sentence] Formula.bot) ∧ (¬ IS12 [sentence.neg] Formula.bot) :=
  is12_conditional_consistency_of_clock ρ SATChecker.solverCode 24 (SATChecker.solver.shortCorrect ρ) hS

theorem conditional_independence (ρ : NEnv) (hS : sentence.truth ρ) :
    (¬ IS12 [] sentence) ∧ (¬ IS12 [] sentence.neg) := by
  refine ⟨sentence_unprovable, ?_⟩
  intro d
  have hneg := is12_truth_sound d ρ (by simp)
  have hf : Formula.bot.truth ρ := hneg hS
  simp only [Formula.bot, Formula.truth, ATerm.eval, Nat.zero_ne_one] at hf

theorem independence_of_no_polynomial_decider (h : ¬ ∃ e k, PolynomialDecider e k) :
    (¬ IS12 [] sentence) ∧ (¬ IS12 [] sentence.neg) :=
  conditional_independence (fun _ => 0) ((sentence_truth_iff_no_polynomial_decider _).mpr h)

theorem consistency_of_no_polynomial_decider (h : ¬ ∃ e k, PolynomialDecider e k) :
    (¬ IS12 [sentence] Formula.bot) ∧ (¬ IS12 [sentence.neg] Formula.bot) :=
  conditional_consistency (fun _ => 0) ((sentence_truth_iff_no_polynomial_decider _).mpr h)

/-- The hypothesis now uses the project's actual TM definition of P for
the frozen binary SAT language. Its NP-hardness is still a separate proof. -/
theorem independence_of_not_inP (h : ¬ PNP.Complexity.inP MachineComplexity.language) :
    (¬ IS12 [] sentence) ∧ (¬ IS12 [] sentence.neg) :=
  conditional_independence (fun _ => 0) ((MachineComplexity.sentence_truth_iff_not_inP _).mpr h)

theorem consistency_of_not_inP (h : ¬ PNP.Complexity.inP MachineComplexity.language) :
    (¬ IS12 [sentence] Formula.bot) ∧ (¬ IS12 [sentence.neg] Formula.bot) :=
  conditional_consistency (fun _ => 0) ((MachineComplexity.sentence_truth_iff_not_inP _).mpr h)

end PNP.Intuitionistic.SATArithmetic.SATIndependence
