import PNP.Intuitionistic.SATRealizability
import PNP.Intuitionistic.ArithmeticInduction
import PNP.Intuitionistic.DeductionTruth

/-! The actual intuitionistic calculus instantiated in the SAT assembly.
The nonlogical IS^1_2 axiom realizers and encoded exhaustive solver remain
explicit obligations. No arbitrary derivation-soundness or length premise
is needed by these theorems.
-/
namespace PNP.Intuitionistic.SATArithmetic

theorem consistency_of_axioms_clock (Ax : Formula → Prop)
    (axioms : ∀ A, Ax A → Uniform A) (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ Deduction Ax [sentence.neg] Formula.bot :=
  consistency_of_soundness_clock (Deduction Ax) ρ e a
    (Deduction.sound axioms ρ) shortCorrect

theorem double_neg_unprovable_of_axioms_clock (Ax : Formula → Prop)
    (axioms : ∀ A, Ax A → Uniform A) (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ Deduction Ax [] sentence.neg.neg := by
  intro d
  apply not_realizable_double_neg sentence ρ (no_realizer_of_clock ρ e a shortCorrect)
  exact Deduction.sound axioms ρ [] sentence.neg.neg (by simp) d

/-- Two-sided consistency under standard truth of the explicit sentence.
This theorem does not identify that truth with P != NP, or Ax with IS^1_2. -/
theorem conditional_consistency_of_axioms_clock (Ax : Formula → Prop)
    (realizerAxioms : ∀ A, Ax A → Uniform A)
    (trueAxioms : ∀ A, Ax A → ∀ ρ, A.truth ρ)
    (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x)
    (hS : sentence.truth ρ) :
    (¬ Deduction Ax [sentence] Formula.bot) ∧
      (¬ Deduction Ax [sentence.neg] Formula.bot) :=
  ⟨Deduction.consistent_of_truth trueAxioms sentence ρ hS,
    consistency_of_axioms_clock Ax realizerAxioms ρ e a shortCorrect⟩

end PNP.Intuitionistic.SATArithmetic
