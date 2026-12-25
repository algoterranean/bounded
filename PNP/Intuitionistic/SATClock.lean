import PNP.Intuitionistic.MachineRuns
import PNP.Intuitionistic.SATIS12

/-! The arithmetic clock premise follows from an exponential-time solver
for the exact frozen verifier language. This discharges the run-certificate
and succinct-clock conversions, not the construction of that solver or the
standard CNF interpretation of the verifier language. -/
namespace PNP.Intuitionistic.SATArithmetic

/-- Membership in the actual arithmetic verifier language. No identification
with ordinary CNF satisfiability is built into this definition. -/
def SATLanguage (x : Nat) : Prop :=
  (sat (.var 2)).truth (fun v => if v = 2 then x else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem satMatrix_free {v : Nat} (hv : v ∈ (sat (.var 2)).freeVars) : v = 2 := by
  have h : (sat (.var 2)).freeVars.all (· == 2) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

theorem satMatrix_truth (ρ : NEnv) : (sat (.var 2)).truth ρ ↔ SATLanguage (ρ 2) := by
  apply Formula.truth_congr
  intro v hv
  have := satMatrix_free hv
  subst v
  rfl

def GoodRun (e k x : Nat) : Prop :=
  ∃ n clock, n + 1 = bitLength x ∧ clock = (n + 2) ^ k ∧
    (((∃ length, length ≤ clock ∧ Execution e x 1 length) ∧ SATLanguage x) ∨
      ((∃ length, length ≤ clock ∧ Execution e x 0 length) ∧ ¬ SATLanguage x))

theorem goodMatrix_truth (ρ : NEnv) :
    goodMatrix.truth ρ ↔ GoodRun (ρ 0) (ρ 1) (ρ 2) := by
  simp only [goodMatrix, good, existsN_two_truth, ands_cons_truth, ands_nil_truth,
    and_true, Formula.truth, Formula.neg, Formula.bot, power_truth, runWithin_truth,
    satMatrix_truth, ATerm.eval, Nat.zero_ne_one, imp_false]
  change (∃ n clock,
    ((ρ.set 3 n).set 4 clock) 3 + 1 = bitLength (((ρ.set 3 n).set 4 clock) 2) ∧
    clock = (((ρ.set 3 n).set 4 clock) 3 + 2) ^ (((ρ.set 3 n).set 4 clock) 1) ∧
    (((∃ length, length ≤ clock ∧ Execution (((ρ.set 3 n).set 4 clock) 0)
      (((ρ.set 3 n).set 4 clock) 2) 1 length) ∧ SATLanguage (((ρ.set 3 n).set 4 clock) 2)) ∨
    ((∃ length, length ≤ clock ∧ Execution (((ρ.set 3 n).set 4 clock) 0)
      (((ρ.set 3 n).set 4 clock) 2) 0 length) ∧ ¬ SATLanguage (((ρ.set 3 n).set 4 clock) 2)))) ↔ _
  simp only [NEnv.set, show (3 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 4 by decide,
    show (2 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide, ite_false, ite_true, GoodRun]

theorem failureAt_iff (ρ : NEnv) (e k x : Nat) :
    failureAt ρ e k x ↔ 1 ≤ x ∧ ¬ GoodRun e k x := by
  change (1 ≤ (((ρ.set 0 e).set 1 k).set 2 x) 2 ∧
    (goodMatrix.truth (((ρ.set 0 e).set 1 k).set 2 x) → (0 : Nat) = 1)) ↔ _
  rw [goodMatrix_truth]
  simp [NEnv.set]

/-- A concrete execution specification still to be supplied by the solver
construction. It refers to the decoded machine and exact verifier language. -/
def ExponentialSolver (e a : Nat) : Prop :=
  ∀ x, 1 ≤ x → ∃ time,
    time ≤ 2 ^ (a * (bitLength x + 1)) ∧
    ((Execution e x 1 time ∧ SATLanguage x) ∨
      (Execution e x 0 time ∧ ¬ SATLanguage x))

theorem ExponentialSolver.shortCorrect {e a : Nat} (h : ExponentialSolver e a)
    (ρ : NEnv) (k x : Nat) (hk : a * (bitLength x + 1) ≤ k) : ¬ failureAt ρ e k x := by
  rw [failureAt_iff]
  rintro ⟨hx, hfail⟩
  obtain ⟨time, htime, hresult⟩ := h x hx
  have hx0 : x ≠ 0 := by omega
  have hlen : bitLength x - 1 + 1 = bitLength x := by simp [bitLength, hx0]
  have hclock : time ≤ (bitLength x - 1 + 2) ^ k :=
    Nat.le_trans htime (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) hk) (Nat.pow_le_pow_left (by omega) k))
  apply hfail
  refine ⟨bitLength x - 1, _, hlen, rfl, ?_⟩
  rcases hresult with ⟨he, hs⟩ | ⟨he, hs⟩
  · exact Or.inl ⟨⟨time, hclock, he⟩, hs⟩
  · exact Or.inr ⟨⟨time, hclock, he⟩, hs⟩

theorem is12_consistency_of_exponential_solver (e a : Nat) (h : ExponentialSolver e a) :
    ¬ IS12 [sentence.neg] Formula.bot :=
  is12_consistency_of_clock (fun _ => 0) e a (h.shortCorrect (fun _ => 0))

theorem is12_double_neg_unprovable_of_exponential_solver (e a : Nat) (h : ExponentialSolver e a) :
    ¬ IS12 [] sentence.neg.neg :=
  is12_double_neg_unprovable_of_clock (fun _ => 0) e a (h.shortCorrect (fun _ => 0))

end PNP.Intuitionistic.SATArithmetic
