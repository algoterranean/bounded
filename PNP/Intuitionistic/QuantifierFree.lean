import PNP.Intuitionistic.Deduction
import PNP.Intuitionistic.CertificateAdequacy

/-! Uniform computational interpretation of quantifier-free arithmetic.

The Boolean tester and canonical realizer are actual typed programs. Their
correctness is uniform in all free numeric parameters. This is stronger than
the pointwise finite-certificate adequacy theorem and supplies realizers for
the BASIC axioms once their standard arithmetic truth has been checked.
-/
namespace PNP.Intuitionistic

def Formula.isQF : Formula → Bool
  | .eq _ _ | .le _ _ => true
  | .conj A B | .disj A B | .imp A B => A.isQF && B.isQF
  | .all _ _ | .ex _ _ => false

theorem Formula.qf_certificate (A : Formula) (h : A.isQF = true) : Certificate A := by
  induction A with
  | eq s t => exact .eq s t
  | le s t => exact .le s t
  | conj A B iha ihb | disj A B iha ihb | imp A B iha ihb =>
      have hh : A.isQF = true ∧ B.isQF = true := by simpa [isQF] using h
      first | exact .conj (iha hh.1) (ihb hh.2)
            | exact .disj (iha hh.1) (ihb hh.2)
            | exact .imp (iha hh.1) (ihb hh.2)
  | all | ex => simp [isQF] at h

/-- Zero means true. Quantified inputs are outside the correctness contract. -/
def Formula.qfTest {Δ : List Ty} (σ : Nat → Term Δ .nat) : Formula → Term Δ .nat
  | .eq s t => .app (.app (.prim .equal) (s.program σ)) (t.program σ)
  | .le s t => .app (.app (.prim .le) (s.program σ)) (t.program σ)
  | .conj A B => .cond (A.qfTest σ) (B.qfTest σ) (.num 1)
  | .disj A B => .cond (A.qfTest σ) (.num 0) (B.qfTest σ)
  | .imp A B => .cond (A.qfTest σ) (B.qfTest σ) (.num 0)
  | .all _ _ | .ex _ _ => .num 1

theorem Formula.qfTest_correct (A : Formula) (h : A.isQF = true)
    {Δ : List Ty} (σ : Nat → Term Δ .nat) (ρ : Env Δ) :
    (A.qfTest σ).eval ρ = 0 ↔ A.truth (fun i => (σ i).eval ρ) := by
  induction A with
  | eq s t | le s t =>
      simp [qfTest, Term.eval, Prim.eval, ATerm.eval_program, truth]
  | conj A B iha ihb | disj A B iha ihb | imp A B iha ihb =>
      have hh : A.isQF = true ∧ B.isQF = true := by simpa [isQF] using h
      have ha := iha hh.1
      have hb := ihb hh.2
      by_cases ht : A.truth (fun i => (σ i).eval ρ)
      · have hz := ha.mpr ht
        simp [qfTest, Term.eval, hz, truth, ht, hb]
      · have hz : (A.qfTest σ).eval ρ ≠ 0 := fun hz => ht (ha.mp hz)
        simp [qfTest, Term.eval, hz, truth, ht, hb]
  | all | ex => simp [isQF] at h

/-- No input realizer is needed to construct canonical data for a true QF
formula. Implication returns the consequent's data and ignores its argument. -/
def Formula.qfRealizer {Δ : List Ty} (σ : Nat → Term Δ .nat) :
    (A : Formula) → Term Δ A.rty
  | .eq _ _ | .le _ _ => .unit
  | .conj A B => .pair (A.qfRealizer σ) (B.qfRealizer σ)
  | .disj A B => .pair (A.qfTest σ) (.pair (A.qfRealizer σ) (B.qfRealizer σ))
  | .imp _ B => .lam (B.qfRealizer σ).weaken
  | .all _ A => .lam (Term.default A.rty)
  | .ex _ A => .pair (.num 0) (Term.default A.rty)

theorem Formula.qfRealizer_correct (A : Formula) (h : A.isQF = true)
    {Δ : List Ty} (σ : Nat → Term Δ .nat) (ρ : Env Δ)
    (ht : A.truth (fun i => (σ i).eval ρ)) :
    Realizes A (fun i => (σ i).eval ρ) ((A.qfRealizer σ).eval ρ) := by
  induction A with
  | eq | le => exact ht
  | conj A B iha ihb =>
      have hh : A.isQF = true ∧ B.isQF = true := by simpa [isQF] using h
      exact ⟨iha hh.1 ht.1, ihb hh.2 ht.2⟩
  | disj A B iha ihb =>
      have hh : A.isQF = true ∧ B.isQF = true := by simpa [isQF] using h
      by_cases ha : A.truth (fun i => (σ i).eval ρ)
      · exact Or.inl ⟨(A.qfTest_correct hh.1 σ ρ).mpr ha, iha hh.1 ha⟩
      · exact Or.inr ⟨fun hz => ha ((A.qfTest_correct hh.1 σ ρ).mp hz),
          ihb hh.2 (ht.resolve_left ha)⟩
  | imp A B _ ihb =>
      have hh : A.isQF = true ∧ B.isQF = true := by simpa [isQF] using h
      intro r hr
      have ha := (A.qf_certificate hh.1).adequate _ |>.mpr ⟨r, hr⟩
      simpa only [qfRealizer, Term.eval, Term.eval_weaken] using ihb hh.2 (ht ha)
  | all | ex => simp [isQF] at h

/-- Checked uniform interpretation of any true quantifier-free axiom schema.
The truth premise is a theorem to prove for each selected arithmetic axiom. -/
theorem Formula.qf_uniform (A : Formula) (h : A.isQF = true)
    (truth : ∀ ρ, A.truth ρ) : Uniform A := by
  intro Δ σ
  exact ⟨A.qfRealizer σ, fun ρ _ => A.qfRealizer_correct h σ ρ (truth _)⟩

end PNP.Intuitionistic
