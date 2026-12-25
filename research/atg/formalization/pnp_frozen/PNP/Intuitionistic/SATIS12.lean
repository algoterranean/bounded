import PNP.Intuitionistic.IS12
import PNP.Intuitionistic.SATDeduction
import PNP.Intuitionistic.PackedArithmetic

/-! SAT assembly for the concrete full IS^1_2 theory. The sole remaining
premise on the negative-consistency side is the encoded solver/clock fact.
Neither arithmetic soundness nor polynomial output length is assumed.
-/
namespace PNP.Intuitionistic.SATArithmetic

theorem is12_consistency_of_clock (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ IS12 [sentence.neg] Formula.bot :=
  consistency_of_axioms_clock IS12Axiom (fun _ h => h.uniform) ρ e a shortCorrect

theorem is12_double_neg_unprovable_of_clock (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ IS12 [] sentence.neg.neg :=
  double_neg_unprovable_of_axioms_clock IS12Axiom (fun _ h => h.uniform) ρ e a shortCorrect

theorem is12_conditional_consistency_of_clock (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x)
    (hS : sentence.truth ρ) :
    (¬ IS12 [sentence] Formula.bot) ∧ (¬ IS12 [sentence.neg] Formula.bot) :=
  conditional_consistency_of_axioms_clock IS12Axiom (fun _ h => h.uniform)
    (fun _ h => h.truth) ρ e a shortCorrect hS

end PNP.Intuitionistic.SATArithmetic
