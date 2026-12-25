import PNP.Intuitionistic.TMCompilation
import PNP.TM.SearchSetup

/-! The actual exhaustive-search controller and raw-input initializer are
connected to the frozen SAT verifier. The remaining explicit premise is a
particular single-assignment checking TM with a restored tape and time bound.
No instance of that premise is provided or postulated here. -/
namespace PNP.Intuitionistic.SATArithmetic.SATSearch

open PNP.TM PNP.TM.Tape

def assignmentTape (x a : Nat) : Tape :=
  BinaryCounter.layout (BinaryCounter.bits a (bitLength x)) []
    ((TMCompilation.word x).map bitToSymbol ++ [.mark])

theorem exhaustive_eq (x : Nat) :
    ExhaustiveSearch.anyFrom (verify x) 0 (2 ^ bitLength x) = decideSAT x := by
  apply Bool.eq_iff_iff.mpr
  rw [ExhaustiveSearch.anyFrom_iff, decideSAT, decide_eq_true_eq, findAssignment_found]
  constructor
  · rintro ⟨a, _, _, ha⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    have hb := verify_assignmentBound ha
    have hp := Nat.two_pow_pos (bitLength x)
    exact ⟨a, by omega, by unfold assignmentBound at hb; omega, ha⟩

theorem word_length {x : Nat} (hx : 1 ≤ x) : (TMCompilation.word x).length + 1 = bitLength x := by
  rw [TMCompilation.word, BlockInput.inputWord_length]
  simp [bitLength, show x ≠ 0 by omega]

theorem run_of_checker (checker : TM n) (x budget : Nat) (hx : 1 ≤ x)
    (hc : ∀ a, a < 2 ^ bitLength x → ∃ t output, t ≤ budget ∧
      steps checker ⟨.running checker.start, assignmentTape x a⟩ t =
        ⟨.halted (if verify x a then .accept else .reject), output⟩ ∧
      TapeEquiv output (assignmentTape x a)) :
    ∃ t, t ≤ SearchSetup.time (bitLength x - 1) +
        2 ^ bitLength x * (budget + 2 * bitLength x + 3) ∧
      (steps (SearchSetup.searchMachine checker)
        (initConfig (SearchSetup.searchMachine checker) (TMCompilation.word x)) t).state =
        .halted (if decideSAT x then .accept else .reject) := by
  have hs : ExhaustiveSearch.CheckerSpec checker (verify x)
      ((TMCompilation.word x).length + 1) budget []
      ((TMCompilation.word x).map bitToSymbol ++ [.mark]) := by
    rw [word_length hx]
    exact hc
  obtain ⟨t, output, ht, hr⟩ := SearchSetup.search_run checker (TMCompilation.word x) (verify x) budget hs
  rw [word_length hx, exhaustive_eq] at hr
  rw [word_length hx] at ht
  have hl : (TMCompilation.word x).length = bitLength x - 1 := by have := word_length hx; omega
  rw [hl] at ht
  exact ⟨t, ht, congrArg Config.state hr⟩

private theorem linear_pow (w : Nat) : w + 4 ≤ 2 ^ (w + 2) := by
  induction w with
  | zero => decide
  | succ w ih => rw [show w + 1 + 2 = (w + 2) + 1 by omega, Nat.pow_succ]; omega

theorem setup_bound (w : Nat) : SearchSetup.time (w - 1) ≤ 2 ^ (2 * w + 5) := by
  have hs : SearchSetup.time (w - 1) ≤ 2 * (w + 4) ^ 2 := by
    have hn : w - 1 ≤ w := by omega
    have hm := Nat.mul_le_mul hn hn
    simp only [SearchSetup.time, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
    omega
  have hp := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (linear_pow w) 2)
  rw [← Nat.pow_mul, ← Nat.pow_succ'] at hp
  change 2 * (w + 4) ^ 2 ≤ 2 ^ ((w + 2) * 2 + 1) at hp
  have he : (w + 2) * 2 + 1 = 2 * w + 5 := by omega
  rw [he] at hp
  exact Nat.le_trans hs hp

private theorem counter_pow (w : Nat) : 2 * w + 3 ≤ 2 ^ (w + 2) := by
  induction w with
  | zero => decide
  | succ w ih => rw [show w + 1 + 2 = (w + 2) + 1 by omega, Nat.pow_succ]; omega

theorem total_bound (b w budget : Nat) (hb : budget ≤ 2 ^ (b * (w + 1))) :
    SearchSetup.time (w - 1) + 2 ^ w * (budget + 2 * w + 3) ≤
      2 ^ ((b + 6) * (w + 1)) := by
  have hc : 2 * w + 3 ≤ 2 ^ (2 * (w + 1)) := by
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show w + 2 ≤ 2 * (w + 1) by omega)
    have hsmall := counter_pow w
    omega
  have hb' : budget ≤ 2 ^ ((b + 2) * (w + 1)) :=
    Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (by
      have := Nat.mul_le_mul_right (w + 1) (show b ≤ b + 2 by omega); omega))
  have hc' : 2 * w + 3 ≤ 2 ^ ((b + 2) * (w + 1)) :=
    Nat.le_trans hc (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hsum : budget + 2 * w + 3 ≤ 2 ^ (((b + 2) * (w + 1)) + 1) := by
    rw [Nat.pow_succ]; omega
  have hsearch := Nat.mul_le_mul_left (2 ^ w) hsum
  rw [← Nat.pow_add] at hsearch
  have he : w + ((b + 2) * (w + 1) + 1) = (b + 3) * (w + 1) := by
    simp [Nat.add_mul]; omega
  rw [he] at hsearch
  have hsearch' : 2 ^ w * (budget + 2 * w + 3) ≤ 2 ^ ((b + 5) * (w + 1)) :=
    Nat.le_trans hsearch (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega)))
  have hsetup : SearchSetup.time (w - 1) ≤ 2 ^ ((b + 5) * (w + 1)) := by
    apply Nat.le_trans (setup_bound w)
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_right (w + 1) (show 5 ≤ b + 5 by omega)
    omega
  have hboth : SearchSetup.time (w - 1) + 2 ^ w * (budget + 2 * w + 3) ≤
      2 ^ ((b + 5) * (w + 1) + 1) := by rw [Nat.pow_succ]; omega
  apply Nat.le_trans hboth
  apply Nat.pow_le_pow_right (by decide)
  simp only [Nat.add_mul]
  omega

/-- The remaining implementation obligation: this is a property of a supplied
finite machine, not a new primitive or axiom. An exponential checker bound
is sufficient; a proved polynomial bound will also suffice. -/
def Checker (checker : TM n) (b : Nat) : Prop :=
  ∀ x, 1 ≤ x → ∀ a, a < 2 ^ bitLength x →
    ∃ t output, t ≤ 2 ^ (b * (bitLength x + 1)) ∧
      steps checker ⟨.running checker.start, assignmentTape x a⟩ t =
        ⟨.halted (if verify x a then .accept else .reject), output⟩ ∧
      TapeEquiv output (assignmentTape x a)

theorem exponentialSolver_of_checker (checker : TM n) (b : Nat) (hc : Checker checker b) :
    ExponentialSolver (TMCompilation.program (SearchSetup.searchMachine checker)).code (b + 11) := by
  have h := TMCompilation.exponentialSolver_of_TM (SearchSetup.searchMachine checker) (b + 6) (by
    intro x hx
    obtain ⟨t, ht, hr⟩ := run_of_checker checker x (2 ^ (b * (bitLength x + 1))) hx (hc x hx)
    exact ⟨t, Nat.le_trans ht (total_bound b (bitLength x) _ (Nat.le_refl _)), hr⟩)
  simpa only [Nat.add_assoc] using h

theorem consistency_of_checker (checker : TM n) (b : Nat) (hc : Checker checker b) :
    ¬ IS12 [sentence.neg] Formula.bot :=
  is12_consistency_of_exponential_solver _ _ (exponentialSolver_of_checker checker b hc)

theorem double_neg_unprovable_of_checker (checker : TM n) (b : Nat) (hc : Checker checker b) :
    ¬ IS12 [] sentence.neg.neg :=
  is12_double_neg_unprovable_of_exponential_solver _ _ (exponentialSolver_of_checker checker b hc)

end PNP.Intuitionistic.SATArithmetic.SATSearch
