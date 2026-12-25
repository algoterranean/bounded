import PNP.Intuitionistic.CheckerMachine
import PNP.Intuitionistic.VerifierWord
import PNP.Intuitionistic.SATSearch

/-! Discharge the single-assignment checker premise for one explicit finite
TM. The numeric verifier's outer guards, original input bits, assignment
sentinel, all parser exits, cleanup and time are included. -/
namespace PNP.Intuitionistic.SATArithmetic.SATChecker

open PNP.TM PNP.TM.Tape PNP.Strings

theorem accepted_length (m a seen : Nat) (clause all openClause : Bool) (source : BitString)
    (h : ParserSemantics.accepts m a seen clause all openClause source = true) : 2 ≤ source.length := by
  cases source with
  | nil => simp only [ParserSemantics.empty, Bool.false_eq_true] at h
  | cons b rest =>
      cases rest with
      | nil => simp only [ParserSemantics.single, Bool.false_eq_true] at h
      | cons c tail => simp only [List.length_cons]; omega

theorem verify_eq {x a : Nat} (hx : 1 ≤ x) (ha : 1 ≤ a) (hw : a < 2 ^ bitLength x) :
    verify x a = ParserSemantics.accepts (AssignmentWord.payloadLength a) a 0 false true false (TMCompilation.word x) := by
  have hl := bitLength_le_of_lt_pow hw
  have hxl : 1 ≤ bitLength x := by simp [bitLength, show x ≠ 0 by omega]
  have hal : 1 ≤ bitLength a := by simp [bitLength, show a ≠ 0 by omega]
  have hm : bitLength a - 1 ≤ bitLength x - 1 := by omega
  dsimp only [verify]
  rw [VerifierWord.runCheck_eq]
  change (decide (1 ≤ x ∧ 1 ≤ a ∧ 2 ≤ bitLength x - 1 ∧ bitLength a - 1 ≤ bitLength x - 1) &&
    ParserSemantics.accepts (AssignmentWord.payloadLength a) a 0 false true false (TMCompilation.word x)) = _
  cases hr : ParserSemantics.accepts (AssignmentWord.payloadLength a) a 0 false true false (TMCompilation.word x) with
  | false => simp only [Bool.and_false]
  | true =>
      have hn := accepted_length _ _ _ _ _ _ _ hr
      rw [TMCompilation.word, BlockInput.inputWord_length] at hn
      simp only [hx, ha, hn, hm, and_self, decide_true, Bool.and_self]

theorem polynomial_run (x a : Nat) (hx : 1 ≤ x) (hw : a < 2 ^ bitLength x) :
    ∃ t output, t ≤ 1000 * (bitLength x + 1) * (bitLength x + 1) * (bitLength x + 1) ∧
      steps CheckerMachine.machine ⟨.running CheckerMachine.machine.start, SATSearch.assignmentTape x a⟩ t =
        ⟨.halted (if verify x a then .accept else .reject), output⟩ ∧
      TapeEquiv output (SATSearch.assignmentTape x a) := by
  by_cases ha : 1 ≤ a
  · obtain ⟨t, output, ht, hr, he⟩ := CheckerMachine.positive ha hw (Nat.le_refl _)
      (TMCompilation.word x) (by have := SATSearch.word_length hx; omega)
    exact ⟨t, output, ht, by simpa only [verify_eq hx ha hw] using hr, he⟩
  · have hz : a = 0 := by omega
    subst a
    obtain ⟨t, ht, hr⟩ := CheckerMachine.zero (bitLength x) (TMCompilation.word x)
    refine ⟨t, SATSearch.assignmentTape x 0, ?_, ?_, TapeEquiv.refl _⟩
    · simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    · have hv : verify x 0 = false := by simp [verify]
      simpa only [hv, Bool.false_eq_true, ↓reduceIte] using hr

private theorem successor_pow (w : Nat) : w + 1 ≤ 2 ^ (w + 1) := by
  induction w with
  | zero => decide
  | succ w ih => rw [show w + 1 + 1 = (w + 1) + 1 by omega, Nat.pow_succ]; omega

theorem exponential_bound (w : Nat) : 1000 * (w + 1) * (w + 1) * (w + 1) ≤ 2 ^ (13 * (w + 1)) := by
  have hp := Nat.pow_le_pow_left (successor_pow w) 3
  have hm := Nat.mul_le_mul (by decide : 1000 ≤ 2 ^ 10) hp
  rw [← Nat.pow_mul, ← Nat.pow_add] at hm
  have he : 10 + (w + 1) * 3 ≤ 13 * (w + 1) := by omega
  exact Nat.le_trans (by simpa only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] using hm)
    (Nat.pow_le_pow_right (by decide) he)

theorem checker : SATSearch.Checker CheckerMachine.machine 13 := by
  intro x hx a hw
  obtain ⟨t, output, ht, hr, he⟩ := polynomial_run x a hx hw
  exact ⟨t, output, Nat.le_trans ht (exponential_bound _), hr, he⟩

def solverCode : Nat := (TMCompilation.program (SearchSetup.searchMachine CheckerMachine.machine)).code

theorem solver : ExponentialSolver solverCode 24 :=
  SATSearch.exponentialSolver_of_checker CheckerMachine.machine 13 checker

end PNP.Intuitionistic.SATArithmetic.SATChecker
