import PNP.Intuitionistic.TermCount
import PNP.Intuitionistic.ConstraintWriter

/-! Count alternatives from an encoded constraint, including empty terms.
The 42-state machine starts on the source's left mark, increments the outer
workspace register once per `00`, stops at `11`, and rewinds to the original
source anchor. Source, selector base, output and exterior frames survive. -/

namespace PNP.Intuitionistic.SATArithmetic.ConstraintCount

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.TM.Tape PNP.Complexity PNP.Problems

def embed (q : Fin 36) : Fin 39 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 39
  | .accept => .running 36
  | .reject => .halted .reject

def loop : TM 39 where
  start := 36
  transition := fun q s =>
    if h : q.val < 36 then
      let tr := TermCount.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 36, .zero => ⟨.running 37, .zero, .right⟩
    | 36, .one => ⟨.running 38, .one, .right⟩
    | 37, .zero | 37, .one => ⟨.running (embed TermCount.machine.start), s, .left⟩
    | 38, .zero => ⟨.running (embed TermCount.machine.start), .zero, .left⟩
    | 38, .one => ⟨.halted .accept, .one, .left⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 36) (s : Symbol) :
    loop.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (TermCount.machine.transition q s).nextState,
        (TermCount.machine.transition q s).write, (TermCount.machine.transition q s).move⟩ := by
  simp [loop, embed, q.isLt]

theorem enter (term : LocalConstraints.Term) (unread : BitString) (count base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps loop ⟨.running loop.start,
      StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) count base word capacity left right⟩ 2 =
      ⟨.running (embed TermCount.machine.start),
        StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) count base word capacity left right⟩ := by
  cases term with
  | nil => rfl
  | cons l term => rcases l with ⟨index, positive⟩; cases positive <;> rfl

theorem finish (unread : BitString) (count base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps loop ⟨.running loop.start, StreamGuard.cursor ([true, true] ++ unread) count base word capacity left right⟩ 2 =
      ⟨.halted .accept, StreamGuard.cursor ([true, true] ++ unread) count base word capacity left right⟩ := rfl

def loopRuntime (count base : Nat) (c : LocalConstraints.Constraint) (remaining written : Nat) : Nat :=
  match c with
  | [] => 2
  | term :: rest => TermCount.runtime term (ConstraintGuard.sourceLength rest + 2 + remaining) count base written + 2 +
      loopRuntime (count + 1) base rest remaining written

theorem loop_run (c : LocalConstraints.Constraint) (unread : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ loopRuntime count base c unread.length word.length ∧
      steps loop ⟨.running loop.start,
        StreamGuard.cursor (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word (c.length + spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true, true] ++ unread) (count + c.length) base word (spare + 1)
          (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ left) right⟩ := by
  induction c generalizing count left with
  | nil =>
      refine ⟨2, Nat.le_refl _, ?_⟩
      simpa [CNFEncoding.clauses] using finish unread count base word (spare + 1) left right
  | cons term c ih =>
      let remaining := CNFEncoding.clauses c ++ [true, true] ++ unread
      let nextLeft := ((CNFEncoding.literals term ++ [false, false]).map bitToSymbol).reverse ++ left
      obtain ⟨a, ha, ht⟩ := TermCount.run term remaining count base word (c.length + spare + 1) left right
      obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run TermCount.machine loop embed resume embedded_transition _ _ _ .accept ht
      obtain ⟨d, hd, hv⟩ := ih (count + 1) nextLeft
      have hr := chain (chain (enter term remaining count base word (c.length + spare + 1 + 1) left right) hu) hv
      refine ⟨2 + b + d, ?_, ?_⟩
      · have hlen : remaining.length = ConstraintGuard.sourceLength c + 2 + unread.length := by
          simp only [remaining, ConstraintGuard.sourceLength, List.length_append, List.length_cons, List.length_nil]
        rw [hlen] at ha
        simp only [loopRuntime]
        omega
      · simpa only [CNFEncoding.clauses, List.map_append, List.reverse_append, List.append_assoc,
          List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, remaining, nextLeft] using hr

def entry : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, .mark, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def rewind : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .one, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem rewind_run (before unread : BitString) (count base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps rewind ⟨.running rewind.start,
      StreamGuard.cursor (true :: unread) count base word capacity ((before.map bitToSymbol).reverse ++ .mark :: left) right⟩
      (before.length + 2) =
      ⟨.halted .accept, ConstraintWriter.inputTape (before ++ true :: unread) count base word capacity left right⟩ := by
  let rest := unread.map bitToSymbol ++ .mark :: StreamGuard.registers count base word capacity right
  have h0 := step_left rewind 0 .one .one (.running 1) ((before.map bitToSymbol).reverse ++ .mark :: left) rest rfl
  have h1 := scan_bits_left rewind 1 before (.mark :: left) (.one :: rest) (by intro b; cases b <;> rfl)
  have h2 : steps rewind ⟨.running 1, fromLeft (.mark :: left) (before.map bitToSymbol ++ .one :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight left (.mark :: (before.map bitToSymbol ++ .one :: rest))⟩ := rfl
  have ht := chain (chain (j := 1) h0 h1) h2
  have he : 1 + before.length + 1 = before.length + 2 := by omega
  rw [he] at ht
  simpa [StreamGuard.cursor, ConstraintWriter.inputTape, BinarySpan.tape, FramedSourceLoop.marked,
    StreamGuard.registers, RemoteAdd.suffix, rest, List.map_append, List.append_assoc, bitToSymbol] using ht

def tail : TM 41 := seq loop rewind
def machine : TM 42 := seq entry tail

def runtime (count base : Nat) (c : LocalConstraints.Constraint) (remaining written : Nat) : Nat :=
  loopRuntime count base c remaining written + ConstraintGuard.sourceLength c + 3

theorem run (c : LocalConstraints.Constraint) (unread : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count base c unread.length word.length ∧
      steps machine ⟨.running machine.start,
        ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word
          (c.length + spare + 1) left right⟩ k =
        ⟨.halted .accept, ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread)
          (count + c.length) base word (spare + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := loop_run c unread count base word spare (.mark :: left) right
  have hr := rewind_run (CNFEncoding.clauses c) (true :: unread) (count + c.length) base word (spare + 1) left right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs loop rewind _ _ _ a (ConstraintGuard.sourceLength c + 2) .accept ht hr
  have he : steps entry ⟨.running entry.start,
      ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word (c.length + spare + 1) left right⟩ 1 =
      ⟨.halted .accept, StreamGuard.cursor (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word
        (c.length + spare + 1) (.mark :: left) right⟩ := rfl
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs entry tail _ _ _ 1 b .accept he hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hv

theorem loopRuntime_le (count base : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : ConstraintGuard.sourceLength c + remaining + count + base + written + 2 ≤ n) :
    loopRuntime count base c remaining written ≤ c.length * (4 * n + 27) + 2 := by
  induction c generalizing count with
  | nil => simp [loopRuntime]
  | cons term c ih =>
      have hlen := ConstraintGuard.sourceLength_cons term c
      have hr := ih (count + 1) (by rw [hlen] at h; omega)
      have ht : TermCount.runtime term (ConstraintGuard.sourceLength c + 2 + remaining) count base written ≤ 4 * n + 25 := by
        simp only [TermCount.runtime, TermCount.delimiterRuntime, FramedOuterIncrement.runtime]
        rw [hlen] at h
        omega
      simp only [loopRuntime, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def polynomial : Polynomial := [5, 28, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 28 * n + 5 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count base : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : ConstraintGuard.sourceLength c + remaining + count + base + written + 2 ≤ n) :
    runtime count base c remaining written ≤ polynomial.eval n := by
  have hl := loopRuntime_le count base c remaining written n h
  have hu := ConstraintGuard.units_le_sourceLength c
  simp only [ConstraintGuard.units] at hu
  have hp := Nat.mul_le_mul_right (4 * n + 27) (show c.length ≤ n by omega)
  have he : n * (4 * n + 27) = 4 * n * n + 27 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (c : LocalConstraints.Constraint) (unread : BitString) (count base n : Nat)
    (word : BitString) (left : List Symbol)
    (h : ConstraintGuard.sourceLength c + unread.length + count + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) (count + c.length) base word 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run c unread count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (ConstraintWriter.input_blank_tail _ _ _ _ (c.length + 0 + 1) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le count base c unread.length word.length n h), actual, ha,
    he.trans (ConstraintWriter.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.ConstraintCount
