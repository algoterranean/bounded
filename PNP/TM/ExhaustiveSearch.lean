import PNP.TM.BinaryCounter
import PNP.TM.Subroutine
import PNP.TM.TapeEquivStep

/-! A finite-control exhaustive-search machine. It repeatedly calls a supplied
checker, then the four-state binary counter on rejection. The checker must
restore the counter layout up to trailing blanks; this file neither assumes an oracle
transition nor supplies the SAT-specific checking machine. -/
namespace PNP.TM.ExhaustiveSearch

open BinaryCounter Tape

def checkState (q : Fin n) : Fin (n + 4) := ⟨q.val, by omega⟩
def countState (q : Fin 4) : Fin (n + 4) := ⟨n + q.val, by omega⟩

def checkReturn : HaltState → MachineState (n + 4)
  | .accept => .halted .accept
  | .reject => .running (countState BinaryCounter.machine.start)

def countReturn (checker : TM n) : HaltState → MachineState (n + 4)
  | .accept => .running (checkState checker.start)
  | .reject => .halted .reject

def machine (checker : TM n) : TM (n + 4) where
  start := checkState checker.start
  transition := fun q s =>
    if h : q.val < n then
      let tr := checker.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState checkState checkReturn tr.nextState, tr.write, tr.move⟩
    else
      let tr := BinaryCounter.machine.transition ⟨q.val - n, by omega⟩ s
      ⟨Subroutine.mapState countState (countReturn checker) tr.nextState, tr.write, tr.move⟩

theorem check_transition (checker : TM n) (q : Fin n) (s : Symbol) :
    (machine checker).transition (checkState q) s =
      ⟨Subroutine.mapState checkState checkReturn (checker.transition q s).nextState,
        (checker.transition q s).write, (checker.transition q s).move⟩ := by
  simp [machine, checkState, q.isLt]

theorem count_transition (checker : TM n) (q : Fin 4) (s : Symbol) :
    (machine checker).transition (countState q) s =
      ⟨Subroutine.mapState countState (countReturn checker) (BinaryCounter.machine.transition q s).nextState,
        (BinaryCounter.machine.transition q s).write, (BinaryCounter.machine.transition q s).move⟩ := by
  simp [machine, countState, show ¬ n + q.val < n by omega]

/-- A specification of an actual supplied TM, including its tape and head
postcondition. Padded halting budgets and immaterial trailing blanks are allowed. -/
def CheckerSpec (checker : TM n) (test : Nat → Bool) (width budget : Nat)
    (older tail : List Symbol) : Prop :=
  ∀ a, a < 2 ^ width → ∃ t output, t ≤ budget ∧
    steps checker ⟨.running checker.start, layout (bits a width) older tail⟩ t =
      ⟨.halted (if test a then .accept else .reject), output⟩ ∧
    TapeEquiv output (layout (bits a width) older tail)

theorem CheckerSpec.of_exact (checker : TM n) (test : Nat → Bool) (width budget : Nat)
    (older tail : List Symbol)
    (h : ∀ a, a < 2 ^ width → ∃ t, t ≤ budget ∧
      steps checker ⟨.running checker.start, layout (bits a width) older tail⟩ t =
        ⟨.halted (if test a then .accept else .reject), layout (bits a width) older tail⟩) :
    CheckerSpec checker test width budget older tail := by
  intro a ha
  obtain ⟨t, ht, hr⟩ := h a ha
  exact ⟨t, _, ht, hr, TapeEquiv.refl _⟩

/-- Transfer a bounded run to any representation of the same tape, without
changing its time or final state. The actual output tape is retained. -/
theorem run_equiv (M : TM n) {s r : MachineState n} {actual input output : Tape} {t : Nat}
    (he : TapeEquiv actual input) (hr : steps M ⟨s, input⟩ t = ⟨r, output⟩) :
    ∃ out, steps M ⟨s, actual⟩ t = ⟨r, out⟩ ∧ TapeEquiv out output := by
  have h := steps_TapeEquiv M s he t
  rw [hr] at h
  refine ⟨(steps M ⟨s, actual⟩ t).tape, ?_, h.2⟩
  cases hc : steps M ⟨s, actual⟩ t
  simp only [hc] at h
  cases h.1
  rfl

def anyFrom (test : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => test a || anyFrom test (a + 1) k

theorem anyFrom_iff (test : Nat → Bool) (a k : Nat) :
    anyFrom test a k = true ↔ ∃ b, a ≤ b ∧ b < a + k ∧ test b = true := by
  induction k generalizing a with
  | zero => simp [anyFrom]; omega
  | succ k ih =>
      rw [anyFrom, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨b, hb, hk, ht⟩)
        · exact ⟨a, Nat.le_refl _, by omega, h⟩
        · exact ⟨b, by omega, by omega, ht⟩
      · rintro ⟨b, hb, hk, ht⟩
        by_cases he : b = a
        · exact Or.inl (he ▸ ht)
        · exact Or.inr ⟨b, by omega, by omega, ht⟩

private theorem check_run (checker : TM n) {test : Nat → Bool} {width budget : Nat}
    {older tail : List Symbol} (hs : CheckerSpec checker test width budget older tail)
    {a : Nat} (ha : a < 2 ^ width) :
    ∃ t output, t ≤ budget ∧
      steps (machine checker)
        ⟨.running (machine checker).start, layout (bits a width) older tail⟩ t =
        ⟨checkReturn (if test a then .accept else .reject), output⟩ ∧
      TapeEquiv output (layout (bits a width) older tail) := by
  obtain ⟨t, output, ht, hr, heq⟩ := hs a ha
  obtain ⟨j, hj, he⟩ := Subroutine.bounded_run checker (machine checker) checkState checkReturn
    (check_transition checker) _ _ t _ hr
  exact ⟨j, output, Nat.le_trans hj ht, he, heq⟩

private theorem count_run (checker : TM n) {width a : Nat} (ha : a < 2 ^ width)
    (older tail : List Symbol) :
    ∃ t, t ≤ 2 * width + 3 ∧
      steps (machine checker)
        ⟨.running (countState BinaryCounter.machine.start), layout (bits a width) older tail⟩ t =
        if a + 1 < 2 ^ width then
          ⟨.running (machine checker).start, layout (bits (a + 1) width) older tail⟩
        else ⟨.halted .reject, layout (bits 0 width) older tail⟩ := by
  by_cases hn : a + 1 < 2 ^ width
  · obtain ⟨t, ht, hr⟩ := successor hn older tail
    obtain ⟨j, hj, he⟩ := Subroutine.bounded_run BinaryCounter.machine (machine checker)
      countState (countReturn checker) (count_transition checker) _ _ t .accept hr
    exact ⟨j, Nat.le_trans hj ht, by simpa [hn, countReturn, machine] using he⟩
  · obtain ⟨t, ht, hr⟩ := exhausted (show a + 1 = 2 ^ width by omega) older tail
    obtain ⟨j, hj, he⟩ := Subroutine.bounded_run BinaryCounter.machine (machine checker)
      countState (countReturn checker) (count_transition checker) _ _ t .reject hr
    exact ⟨j, Nat.le_trans hj ht, by simpa [hn, countReturn] using he⟩

/-- Search every remaining counter value. The step bound includes every
checker call and every carry, including exhaustion. The finite machine
depends only on the checker, not on the counter width or search range. -/
theorem search_from (checker : TM n) {test : Nat → Bool} {width budget : Nat}
    {older tail : List Symbol} (hs : CheckerSpec checker test width budget older tail)
    (a remaining : Nat) (ha : a < 2 ^ width) (hrange : a + remaining = 2 ^ width) :
    ∃ t output, t ≤ remaining * (budget + 2 * width + 3) ∧
      steps (machine checker)
        ⟨.running (machine checker).start, layout (bits a width) older tail⟩ t =
        ⟨.halted (if anyFrom test a remaining then .accept else .reject), output⟩ := by
  induction remaining generalizing a with
  | zero => omega
  | succ remaining ih =>
      obtain ⟨j, checkedTape, hj, hc, hcheckTape⟩ := check_run checker hs ha
      have hbudget : budget ≤ (remaining + 1) * (budget + 2 * width + 3) := by
        have := Nat.mul_le_mul_right (budget + 2 * width + 3) (show 1 ≤ remaining + 1 by omega)
        simp only [Nat.one_mul] at this
        omega
      cases htest : test a with
      | true =>
          exact ⟨j, _, Nat.le_trans hj hbudget, by simpa [anyFrom, htest, checkReturn] using hc⟩
      | false =>
          simp only [htest, Bool.false_eq_true, ↓reduceIte, checkReturn] at hc
          obtain ⟨k, hk, hn⟩ := count_run checker ha older tail
          cases remaining with
          | zero =>
              have hl : ¬ a + 1 < 2 ^ width := by omega
              simp only [hl, ↓reduceIte] at hn
              obtain ⟨output, hout, _⟩ := run_equiv (machine checker) hcheckTape hn
              refine ⟨j + k, output, ?_, ?_⟩
              · simp only [Nat.zero_add, Nat.one_mul]; omega
              · rw [steps_add, hc, hout]; simp [anyFrom, htest]
          | succ r =>
              have hl : a + 1 < 2 ^ width := by omega
              simp only [hl, ↓reduceIte] at hn
              obtain ⟨countedTape, hcount, hcountTape⟩ := run_equiv (machine checker) hcheckTape hn
              obtain ⟨l, output, hb, ht⟩ := ih (a + 1) hl (by omega)
              obtain ⟨finalTape, hfinal, _⟩ := run_equiv (machine checker) hcountTape ht
              refine ⟨j + k + l, finalTape, ?_, ?_⟩
              · rw [Nat.add_mul, Nat.one_mul]
                omega
              · rw [steps_add, steps_add, hc, hcount, hfinal]
                simp [anyFrom, htest]

theorem search_all (checker : TM n) {test : Nat → Bool} {width budget : Nat}
    {older tail : List Symbol} (hs : CheckerSpec checker test width budget older tail) :
    ∃ t output, t ≤ 2 ^ width * (budget + 2 * width + 3) ∧
      steps (machine checker)
        ⟨.running (machine checker).start, layout (bits 0 width) older tail⟩ t =
        ⟨.halted (if anyFrom test 0 (2 ^ width) then .accept else .reject), output⟩ :=
  search_from checker hs 0 (2 ^ width) (Nat.two_pow_pos width) (by omega)

end PNP.TM.ExhaustiveSearch
