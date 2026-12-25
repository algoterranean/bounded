import PNP.Intuitionistic.ConstraintGuard
import PNP.Intuitionistic.SelectorPrepare

/-! A fixed 375-state writer for one complete local constraint. The source
and its alternative count are supplied on tape. The machine emits the selector
clause followed by all guards, with exactly the frozen compiler's output.
The old count anchor becomes binary padding beyond the unread source, allowing
the guard traversal to reach its two-register workspace. Computing that count
and generating the source from a raw bounded-acceptance instance remain separate.
-/

namespace PNP.Intuitionistic.SATArithmetic.ConstraintWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.SegmentScan
open PNP.TM.RemoteUnaryAppend PNP.TM.Tape PNP.Complexity PNP.Problems

def inputTape (source : BitString) (count base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  BinarySpan.tape source (RemoteAdd.suffix count [] 0 (RemoteAdd.suffix base word capacity right)) left

def padding (count : Nat) : BitString := false :: List.replicate count true

/-- Remove the obsolete count anchor and rewind through the binary source. -/
def merge : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .zero, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem merge_run (source : BitString) (count base old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps merge ⟨.running merge.start,
      RemoteAdd.inputTape count base old word capacity (BinarySpan.frame source left) right⟩
      (source.length + 2) =
      ⟨.halted .accept, StreamGuard.cursor (source ++ padding count) base old word capacity (.mark :: left) right⟩ := by
  let rest := RemoteAdd.suffix count [] 0 (StreamGuard.registers base old word capacity right)
  have hs := step_left merge 0 .mark .zero (.running 1) (BinarySpan.frame source left) rest rfl
  have hw := scan_bits_left merge 1 source (.mark :: left) (.zero :: rest) (by intro b; cases b <;> rfl)
  have hh : steps merge ⟨.running 1, fromLeft (.mark :: left) (source.map bitToSymbol ++ .zero :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight (.mark :: left) (source.map bitToSymbol ++ .zero :: rest)⟩ := rfl
  have ht := chain (chain (j := 1) hs hw) hh
  have he : 1 + source.length + 1 = source.length + 2 := by omega
  rw [he] at ht
  simpa [rest, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, BinarySpan.frame,
    StreamGuard.cursor, StreamGuard.registers, padding, List.map_append, List.map_replicate,
    List.append_assoc, bitToSymbol] using ht

def returnSource : TM 4 := seq outward merge
def prepareTail : TM 80 := seq SelectorPrepare.machine returnSource
def prepare : TM 82 := seq BinarySpan.inward prepareTail
def machine : TM 375 := seq prepare ConstraintGuard.machine

def prepareRuntime (base count sourceLength written : Nat) : Nat :=
  SelectorPrepare.runtime base count written + 2 * sourceLength + count + 6

theorem prepare_run (source : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ prepareRuntime base count source.length word.length ∧
      steps prepare ⟨.running prepare.start,
        inputTape source count base word (SelectorWriter.space base count + spare + 2) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor (source ++ padding count) base 0
          (word ++ SelectorWriter.clause base count) (spare + count + 1) (.mark :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := SelectorPrepare.run count base word spare (BinarySpan.frame source left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs outward merge _ _ _ (count + 2) (source.length + 2) .accept
    (RemoteAdd.outward_run count base 0 (word ++ SelectorWriter.clause base count)
      (spare + count + 1) (BinarySpan.frame source left) right)
    (merge_run source count base 0 (word ++ SelectorWriter.clause base count) (spare + count + 1) left right)
  obtain ⟨d, hd, hv⟩ := seq_bounded_runs SelectorPrepare.machine returnSource _ _ _ a b .accept ht hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward prepareTail _ _ _ (source.length + 2) d .accept
    (BinarySpan.inward_run source (RemoteAdd.suffix count [] 0
      (RemoteAdd.suffix base word (SelectorWriter.space base count + spare + 2) right)) left) hv
  exact ⟨k, by simp only [prepareRuntime]; omega, hr⟩

def output (base : Nat) (c : LocalConstraints.Constraint) : BitString :=
  SelectorWriter.clause base c.length ++ ConstraintGuard.output base c

theorem output_encode (base : Nat) (c : LocalConstraints.Constraint) :
    output base c = CNFEncoding.clauses (LocalConstraints.encode base c) := by
  rw [output, SelectorWriter.clause_selectors, ConstraintGuard.output_guards,
    LocalConstraints.encode, CNFEncoding.clauses_append]

def runtime (base : Nat) (c : LocalConstraints.Constraint) (remaining written : Nat) : Nat :=
  prepareRuntime base c.length (ConstraintGuard.sourceLength c + 2 + remaining) written +
    ConstraintGuard.runtime base 0 c (remaining + 1 + c.length)
      (written + (SelectorWriter.clause base c.length).length)

def space (base : Nat) (c : LocalConstraints.Constraint) : Nat :=
  SelectorWriter.space base c.length + ConstraintGuard.space base c

theorem run (c : LocalConstraints.Constraint) (unread : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base c unread.length word.length ∧
      steps machine ⟨.running machine.start,
        inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) c.length base word
          (space base c + spare + 2) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true, true] ++ unread ++ padding c.length) (base + c.length) 0
          (word ++ output base c) (spare + c.length + ConstraintGuard.freed 0 c + 1)
          (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ .mark :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := prepare_run (CNFEncoding.clauses c ++ [true, true] ++ unread)
    c.length base word (ConstraintGuard.space base c + spare) left right
  obtain ⟨b, hb, hu⟩ := ConstraintGuard.run c (unread ++ padding c.length) base 0
    (word ++ SelectorWriter.clause base c.length) (spare + c.length) (.mark :: left) right
  have ht' := ht
  simp only [List.append_assoc, Nat.add_assoc] at ht'
  simp only [List.append_assoc, Nat.add_assoc] at hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs prepare ConstraintGuard.machine _ _ _ a b .accept ht' hu
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      padding, Nat.reduceAdd, Nat.add_comm] at ha hb
    simp only [runtime, ConstraintGuard.sourceLength]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at *
    omega
  · simpa only [space, output, ConstraintGuard.finalIndex_zero, List.append_assoc, Nat.add_assoc] using hr

theorem selector_length_le (base count n : Nat) (h : base + count ≤ n) :
    (SelectorWriter.clause base count).length ≤ n * n + 3 * n + 2 := by
  have hl := SelectorWriter.literals_length_le base count
  have hp := Nat.mul_le_mul (show count ≤ n by omega) (show base + count + 3 ≤ n + 3 by omega)
  have he : n * (n + 3) = n * n + 3 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  simp only [SelectorWriter.clause, List.length_append, List.length_cons, List.length_nil]
  omega

def guardSizePolynomial : Polynomial := [3, 5, 1]

theorem guardSizePolynomial_eval (n : Nat) : guardSizePolynomial.eval n = n * n + 5 * n + 3 := by
  simp [guardSizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

def polynomial : Polynomial := Polynomial.add
  (Polynomial.add SelectorPrepare.polynomial [6, 3])
  (Polynomial.compose ConstraintGuard.polynomial guardSizePolynomial)

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = SelectorPrepare.polynomial.eval n + (3 * n + 6) +
      ConstraintGuard.polynomial.eval (n * n + 5 * n + 3) := by
  simp [polynomial, Polynomial.eval_add, Polynomial.eval_compose, guardSizePolynomial_eval,
    Polynomial.eval, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (base : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : ConstraintGuard.sourceLength c + remaining + base + written + 2 ≤ n) :
    runtime base c remaining written ≤ polynomial.eval n := by
  have hu := ConstraintGuard.units_le_sourceLength c
  simp only [ConstraintGuard.units] at hu
  have hs := SelectorPrepare.runtime_le base c.length written n (by omega)
  have hl := selector_length_le base c.length n (by omega)
  have hg := ConstraintGuard.runtime_le base 0 c (remaining + 1 + c.length)
    (written + (SelectorWriter.clause base c.length).length) (n * n + 5 * n + 3) (by omega)
  rw [runtime, prepareRuntime, polynomial_eval]
  omega

theorem input_blank_tail (source : BitString) (count base : Nat) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape source count base word capacity left []) (inputTape source count base word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (source.map bitToSymbol ++ .mark ::
    (List.replicate count .one ++ .mark :: (List.replicate base .one ++ .mark :: word.map bitToSymbol))) capacity
  simpa [inputTape, BinarySpan.tape, FramedSourceLoop.marked, RemoteAdd.suffix, fromRight, List.append_assoc] using ht

theorem run_blank_tail (c : LocalConstraints.Constraint) (unread : BitString) (base n : Nat)
    (word : BitString) (left : List Symbol)
    (h : ConstraintGuard.sourceLength c + unread.length + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread) c.length base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (StreamGuard.cursor ([true, true] ++ unread ++ padding c.length) (base + c.length) 0
          (word ++ CNFEncoding.clauses (LocalConstraints.encode base c)) 0
          (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ .mark :: left) []) := by
  obtain ⟨k, hk, ht⟩ := run c unread base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail (CNFEncoding.clauses c ++ [true, true] ++ unread) c.length base word
      (space base c + 0 + 2) left).symm ht
  refine ⟨k, Nat.le_trans hk (runtime_le base c unread.length word.length n h), actual, ha, ?_⟩
  rw [output_encode] at he
  exact he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)

end PNP.Intuitionistic.SATArithmetic.ConstraintWriter
