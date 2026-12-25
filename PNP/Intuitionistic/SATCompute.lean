import PNP.Intuitionistic.VerifierCompute
import PNP.Intuitionistic.SATClock

/-! Exhaustive assignment search for the exact arithmetic SAT language.
This constructs a Lean algorithm, not an encoded Turing machine or its
exponential execution bound. -/
namespace PNP.Intuitionistic.SATArithmetic

theorem verify_bounds {x a : Nat} (h : verify x a = true) :
    1 ≤ a ∧ bitLength a ≤ bitLength x := by
  obtain ⟨_, ha, n, m, hn, hm, _, hmn, _⟩ := (verify_iff x a).mp h
  exact ⟨ha, by omega⟩

theorem sat_truth (x : ATerm) (ρ : NEnv) :
    (sat x).truth ρ ↔ ∃ a, verify (x.eval ρ) a = true := by
  have hx (σ : NEnv) (v k : Nat) (hv : fresh [x] ≤ v) :
      x.eval (σ.set v k) = x.eval σ := eval_set_ge_fresh (by simp) σ v k hv
  simp only [sat, existsN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, Nat.add_zero, Formula.truth,
    ands_cons_truth, ands_nil_truth, and_true, verifier_compute, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hx]
  constructor
  · rintro ⟨a, _, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (verify_bounds ha).1, (verify_bounds ha).2, ha⟩

def assignmentBound (x : Nat) : Nat := 2 ^ bitLength x - 1

theorem verify_assignmentBound {x a : Nat} (h : verify x a = true) : a ≤ assignmentBound x := by
  have hlen := (verify_bounds h).2
  have hlt := Nat.lt_of_lt_of_le (lt_two_pow_bitLength a)
    (Nat.pow_le_pow_right (by decide) hlen)
  unfold assignmentBound
  omega

/-- The sentinel is assignmentBound x + 1; successful outputs are assignments. -/
def findAssignment (x : Nat) : Nat :=
  boundedSearch (fun a => if verify x a then 0 else 1) (assignmentBound x)

def decideSAT (x : Nat) : Bool := decide (findAssignment x ≤ assignmentBound x)

theorem findAssignment_found (x : Nat) :
    findAssignment x ≤ assignmentBound x ↔ ∃ a, verify x a = true := by
  rw [findAssignment, boundedSearch_found]
  constructor
  · rintro ⟨a, _, ha⟩
    refine ⟨a, ?_⟩
    split at ha
    · assumption
    · contradiction
  · rintro ⟨a, ha⟩
    exact ⟨a, verify_assignmentBound ha, by simp [ha]⟩

theorem decideSAT_correct (x : Nat) : decideSAT x = true ↔ SATLanguage x := by
  simp only [decideSAT, decide_eq_true_eq, findAssignment_found, SATLanguage, sat_truth, ATerm.eval]
  rfl

theorem findAssignment_correct {x : Nat} (h : decideSAT x = true) : verify x (findAssignment x) = true := by
  have hf : findAssignment x ≤ assignmentBound x := of_decide_eq_true h
  have hz := boundedSearch_zero (fun a => if verify x a then 0 else 1) (assignmentBound x) hf
  change (if verify x (findAssignment x) then 0 else 1) = 0 at hz
  split at hz
  · assumption
  · contradiction

theorem findAssignment_sentinel {x : Nat} (h : decideSAT x = false) :
    findAssignment x = assignmentBound x + 1 := by
  have hn : ¬ findAssignment x ≤ assignmentBound x := of_decide_eq_false h
  have hb := boundedSearch_le (fun a => if verify x a then 0 else 1) (assignmentBound x)
  change findAssignment x ≤ assignmentBound x + 1 at hb
  omega

theorem sat_compute (x : ATerm) (ρ : NEnv) :
    (sat x).truth ρ ↔ decideSAT (x.eval ρ) = true := by
  rw [sat_truth, decideSAT, decide_eq_true_eq, findAssignment_found]

end PNP.Intuitionistic.SATArithmetic
