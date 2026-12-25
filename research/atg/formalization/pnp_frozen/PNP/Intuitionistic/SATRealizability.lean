import PNP.Intuitionistic.SATArithmetic
import PNP.Intuitionistic.FeasibleLength
import PNP.Complexity.SuccinctClockWitness

/-! The actual arithmetic sentence's selector projection and consistency
assembly. The polynomial output-length obligation is discharged for the
actual term language. IS^1_2 soundness and the exhaustive SAT runtime theorem
remain explicit hypotheses.
-/
namespace PNP.Intuitionistic.SATArithmetic

open PNP.Complexity.SuccinctClockWitness

set_option maxRecDepth 10000

noncomputable def selector (r : H sentence.rty) : H (.arr .nat (.arr .nat .nat)) :=
  ⟨fun e k => (r.val e k).1, by
    refine ⟨.lam (.lam (.fst (.app
      (.app r.code.weaken.weaken (.var (.there .here))) (.var .here)))), ?_⟩
    funext e k
    simp only [Term.eval, Term.eval_weaken, Env.cons, H.eval_code]⟩

def failureAt (ρ : NEnv) (e k x : Nat) : Prop :=
  failMatrix.truth (((ρ.set 0 e).set 1 k).set 2 x)

/-- A realizer must print the actual existential word code. -/
theorem selector_spec (ρ : NEnv) (r : H sentence.rty)
    (hr : Realizes sentence ρ r.val) (e k : Nat) :
    failureAt ρ e k ((selector r).val e k) := by
  apply (fail_adequate _).mpr
  exact ⟨((r.app (H.num e)).app (H.num k)).snd, hr e k⟩

/-- The output-length property used by the original three-premise assembly. -/
def FirstOrderLengthBound : Prop :=
  ∀ f : H (.arr .nat .nat), PolynomialLengthBound bitLength f.val

theorem firstOrderLengthBound : FirstOrderLengthBound := firstOrder_polynomialLength

/-- This short-input premise concerns the explicit arithmetic matrix,
so replacing the SAT/machine correctness bridge by a different predicate
cannot silently close the theorem. -/
theorem no_realizer_of_length_and_clock (ρ : NEnv) (e a : Nat)
    (lengthBound : FirstOrderLengthBound)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ Realizable sentence ρ := by
  rintro ⟨r, hr⟩
  let g : H (.arr .nat .nat) := (selector r).app (H.num e)
  apply not_refutes_every_clock bitLength g.val a (failureAt ρ e)
    (lengthBound g) shortCorrect
  exact fun k => selector_spec ρ r hr e k

/-- Checked assembly, not an instantiation with an IS^1_2 calculus. -/
theorem consistency_of_soundness_length_clock
    (D : List Formula → Formula → Prop) (ρ : NEnv) (e a : Nat)
    (sound : DerivationSound D ρ) (lengthBound : FirstOrderLengthBound)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ D [sentence.neg] Formula.bot :=
  neg_extension_consistent D ρ sound sentence
    (no_realizer_of_length_and_clock ρ e a lengthBound shortCorrect)

/-- The concrete program domain needs no remaining length hypothesis. -/
theorem no_realizer_of_clock (ρ : NEnv) (e a : Nat)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ Realizable sentence ρ :=
  no_realizer_of_length_and_clock ρ e a firstOrderLengthBound shortCorrect

/-- Two remaining bridges: actual arithmetic deduction soundness and the
encoded exhaustive solver. Neither is discharged by this assembly theorem. -/
theorem consistency_of_soundness_clock
    (D : List Formula → Formula → Prop) (ρ : NEnv) (e a : Nat)
    (sound : DerivationSound D ρ)
    (shortCorrect : ∀ k x, a * (bitLength x + 1) ≤ k → ¬ failureAt ρ e k x) :
    ¬ D [sentence.neg] Formula.bot :=
  consistency_of_soundness_length_clock D ρ e a sound firstOrderLengthBound shortCorrect

end PNP.Intuitionistic.SATArithmetic
