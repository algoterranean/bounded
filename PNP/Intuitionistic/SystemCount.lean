import PNP.Intuitionistic.SystemWriter

/-! Count every alternative in a tagged source system, preserving the source.
The 43-state machine skips system flags and constraint delimiters, increments
once at each term delimiter, and rewinds to the original marked source anchor.
The starting count, selector base and output are all ordinary tape fields. -/

namespace PNP.Intuitionistic.SATArithmetic.SystemCount

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.Tape PNP.Complexity PNP.Problems

def bodyBits : LocalConstraints.System → BitString
  | [] => []
  | c :: rest => false :: (CNFEncoding.clauses c ++ [true, true] ++ bodyBits rest)

theorem source_eq (s : LocalConstraints.System) : SystemWriter.source s = bodyBits s ++ [true] := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [SystemWriter.source, bodyBits, ih, List.append_assoc]

theorem body_length (s : LocalConstraints.System) : (bodyBits s).length + 1 = SystemWriter.sourceLength s := by
  simp [SystemWriter.sourceLength, source_eq]

def embed (q : Fin 36) : Fin 40 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 40
  | .accept => .running 37
  | .reject => .halted .reject

def loop : TM 40 where
  start := 36
  transition := fun q s =>
    if h : q.val < 36 then
      let tr := TermCount.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 36, .zero => ⟨.running 37, .zero, .right⟩
    | 36, .one => ⟨.halted .accept, .one, .stay⟩
    | 37, .zero => ⟨.running 38, .zero, .right⟩
    | 37, .one => ⟨.running 39, .one, .right⟩
    | 38, .zero | 38, .one => ⟨.running (embed TermCount.machine.start), s, .left⟩
    | 39, .zero => ⟨.running (embed TermCount.machine.start), .zero, .left⟩
    | 39, .one => ⟨.running 36, .one, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 36) (s : Symbol) :
    loop.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (TermCount.machine.transition q s).nextState,
        (TermCount.machine.transition q s).write, (TermCount.machine.transition q s).move⟩ := by
  simp [loop, embed, q.isLt]

theorem enter (term : LocalConstraints.Term) (unread : BitString) (count base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps loop ⟨.running 37,
      StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) count base word capacity left right⟩ 2 =
      ⟨.running (embed TermCount.machine.start),
        StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) count base word capacity left right⟩ := by
  cases term with
  | nil => rfl
  | cons l term => rcases l with ⟨index, positive⟩; cases positive <;> rfl

theorem constraint_run (c : LocalConstraints.Constraint) (unread : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ ConstraintCount.loopRuntime count base c unread.length word.length ∧
      steps loop ⟨.running 37,
        StreamGuard.cursor (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word (c.length + spare + 1) left right⟩ k =
        ⟨.running loop.start, StreamGuard.cursor unread (count + c.length) base word (spare + 1)
          (((CNFEncoding.clauses c ++ [true, true]).map bitToSymbol).reverse ++ left) right⟩ := by
  induction c generalizing count left with
  | nil => exact ⟨2, Nat.le_refl _, by simpa [CNFEncoding.clauses] using (show
      steps loop ⟨.running 37, StreamGuard.cursor ([true, true] ++ unread) count base word (spare + 1) left right⟩ 2 =
      ⟨.running loop.start, StreamGuard.cursor unread count base word (spare + 1) (.one :: .one :: left) right⟩ from rfl)⟩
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
        simp only [ConstraintCount.loopRuntime]
        omega
      · simpa only [CNFEncoding.clauses, List.map_append, List.reverse_append, List.append_assoc,
          List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, remaining, nextLeft] using hr

def loopRuntime (count base : Nat) (s : LocalConstraints.System) (remaining written : Nat) : Nat :=
  match s with
  | [] => 1
  | c :: rest => ConstraintCount.loopRuntime count base c (SystemWriter.sourceLength rest + remaining) written + 1 +
      loopRuntime (count + c.length) base rest remaining written

theorem loop_run (s : LocalConstraints.System) (extra : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ loopRuntime count base s extra.length word.length ∧
      steps loop ⟨.running loop.start, StreamGuard.cursor (SystemWriter.source s ++ extra) count base word
        (LocalConstraints.alternatives s + spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true] ++ extra) (count + LocalConstraints.alternatives s) base word
          (spare + 1) (((bodyBits s).map bitToSymbol).reverse ++ left) right⟩ := by
  induction s generalizing count left with
  | nil => exact ⟨1, Nat.le_refl _, by simp only [SystemWriter.source, LocalConstraints.alternatives,
      bodyBits, List.map_nil, List.reverse_nil, List.nil_append, Nat.add_zero, Nat.zero_add]; rfl⟩
  | cons c s ih =>
      let unread := SystemWriter.source s ++ extra
      let nextLeft := (((CNFEncoding.clauses c ++ [true, true]).map bitToSymbol).reverse ++ .zero :: left)
      obtain ⟨a, ha, ht⟩ := constraint_run c unread count base word (LocalConstraints.alternatives s + spare) (.zero :: left) right
      obtain ⟨b, hb, hu⟩ := ih (count + c.length) nextLeft
      have h0 : steps loop ⟨.running loop.start,
          StreamGuard.cursor (false :: (CNFEncoding.clauses c ++ [true, true] ++ unread)) count base word
            (c.length + (LocalConstraints.alternatives s + spare) + 1) left right⟩ 1 =
          ⟨.running 37, StreamGuard.cursor (CNFEncoding.clauses c ++ [true, true] ++ unread) count base word
            (c.length + (LocalConstraints.alternatives s + spare) + 1) (.zero :: left) right⟩ := rfl
      have hr := chain (chain h0 ht) hu
      refine ⟨1 + a + b, ?_, ?_⟩
      · simp only [unread, List.length_append] at ha
        simp only [loopRuntime, SystemWriter.sourceLength]
        omega
      · simpa [SystemWriter.source, bodyBits, LocalConstraints.alternatives, unread, nextLeft,
          List.map_append, List.reverse_append, List.append_assoc, bitToSymbol,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def tail : TM 42 := seq loop ConstraintCount.rewind
def machine : TM 43 := seq ConstraintCount.entry tail

def runtime (count base : Nat) (s : LocalConstraints.System) (remaining written : Nat) : Nat :=
  loopRuntime count base s remaining written + (bodyBits s).length + 3

theorem run (s : LocalConstraints.System) (extra : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count base s extra.length word.length ∧
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape (SystemWriter.source s ++ extra) count base word
        (LocalConstraints.alternatives s + spare + 1) left right⟩ k =
        ⟨.halted .accept, ConstraintWriter.inputTape (SystemWriter.source s ++ extra)
          (count + LocalConstraints.alternatives s) base word (spare + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := loop_run s extra count base word spare (.mark :: left) right
  have hr := ConstraintCount.rewind_run (bodyBits s) extra (count + LocalConstraints.alternatives s) base word (spare + 1) left right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs loop ConstraintCount.rewind _ _ _ a ((bodyBits s).length + 2) .accept ht hr
  have he : steps ConstraintCount.entry ⟨.running ConstraintCount.entry.start,
      ConstraintWriter.inputTape (SystemWriter.source s ++ extra) count base word (LocalConstraints.alternatives s + spare + 1) left right⟩ 1 =
      ⟨.halted .accept, StreamGuard.cursor (SystemWriter.source s ++ extra) count base word
        (LocalConstraints.alternatives s + spare + 1) (.mark :: left) right⟩ := rfl
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs ConstraintCount.entry tail _ _ _ 1 b .accept he hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa [source_eq, List.append_assoc] using hv

theorem loopRuntime_le (count base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : SystemWriter.sourceLength s + remaining + count + base + written + 2 ≤ n) :
    loopRuntime count base s remaining written ≤ (LocalConstraints.alternatives s + s.length) * (4 * n + 30) + 1 := by
  induction s generalizing count with
  | nil => simp [loopRuntime, LocalConstraints.alternatives]
  | cons c s ih =>
      have hc := ConstraintGuard.units_le_sourceLength c
      simp only [ConstraintGuard.units] at hc
      have hh := h
      rw [SystemWriter.sourceLength_cons] at hh
      have hr := ih (count + c.length) (by omega)
      have hw := ConstraintCount.loopRuntime_le count base c (SystemWriter.sourceLength s + remaining) written n (by omega)
      simp only [loopRuntime, LocalConstraints.alternatives, List.length_cons, Nat.add_mul, Nat.one_mul] at *
      have hp := Nat.mul_le_mul_left c.length (show 4 * n + 27 ≤ 4 * n + 30 by omega)
      omega

def polynomial : Polynomial := [4, 31, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 31 * n + 4 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : SystemWriter.sourceLength s + remaining + count + base + written + 2 ≤ n) :
    runtime count base s remaining written ≤ polynomial.eval n := by
  have hr := loopRuntime_le count base s remaining written n h
  have hu := SystemWriter.units_le_sourceLength s
  simp only [SystemWriter.units] at hu
  have hb := body_length s
  have hp := Nat.mul_le_mul_right (4 * n + 30) (show LocalConstraints.alternatives s + s.length ≤ n by omega)
  have he : n * (4 * n + 30) = 4 * n * n + 30 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (s : LocalConstraints.System) (extra : BitString) (count base n : Nat)
    (word : BitString) (left : List Symbol)
    (h : SystemWriter.sourceLength s + extra.length + count + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape (SystemWriter.source s ++ extra) count base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (ConstraintWriter.inputTape (SystemWriter.source s ++ extra) (count + LocalConstraints.alternatives s) base word 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run s extra count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (ConstraintWriter.input_blank_tail _ _ _ _ (LocalConstraints.alternatives s + 0 + 1) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le count base s extra.length word.length n h), actual, ha,
    he.trans (ConstraintWriter.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.SystemCount
