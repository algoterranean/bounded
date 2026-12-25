import PNP.Intuitionistic.ConstraintAdvance

/-! A tape-controlled writer for a whole local-constraint system. The internal
source stream uses 0 before each encoded constraint and 1 after the system.
This is a workspace representation, not a change to the frozen SAT format.
The fixed 430-state machine computes each alternative count, emits the exact
compiler clauses, and prepares its registers for the next constraint. -/

namespace PNP.Intuitionistic.SATArithmetic.SystemWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.Tape PNP.Complexity PNP.Problems

def source : LocalConstraints.System → BitString
  | [] => [true]
  | c :: rest => false :: (CNFEncoding.clauses c ++ [true, true] ++ source rest)

def sourceLength (s : LocalConstraints.System) : Nat := (source s).length

theorem sourceLength_cons (c : LocalConstraints.Constraint) (s : LocalConstraints.System) :
    sourceLength (c :: s) = ConstraintGuard.sourceLength c + 3 + sourceLength s := by
  simp [sourceLength, source, ConstraintGuard.sourceLength]
  omega

/-- Consumed 0 flags become source anchors; all constraint bits are preserved. -/
def consumed : LocalConstraints.System → List Symbol
  | [] => []
  | c :: rest => .mark :: ((CNFEncoding.clauses c).map bitToSymbol ++ [.one, .one] ++ consumed rest)

def padding : LocalConstraints.System → BitString
  | [] => []
  | c :: rest => ConstraintWriter.padding c.length ++ padding rest

def output (base : Nat) (s : LocalConstraints.System) : BitString :=
  CNFEncoding.clauses (LocalConstraints.compile base s)

theorem output_cons (base : Nat) (c : LocalConstraints.Constraint) (s : LocalConstraints.System) :
    output base (c :: s) = ConstraintWriter.output base c ++ output (base + c.length) s := by
  simp [output, LocalConstraints.compile, CNFEncoding.clauses_append, ConstraintWriter.output_encode]

def space (base : Nat) : LocalConstraints.System → Nat
  | [] => 0
  | c :: rest => CountedConstraintWriter.space base c + 1 + space (base + c.length) rest

def freed : LocalConstraints.System → Nat
  | [] => 0
  | c :: rest => c.length + ConstraintGuard.freed 0 c + freed rest

def runtime (base : Nat) (s : LocalConstraints.System) (remaining written : Nat) : Nat :=
  match s with
  | [] => 1
  | c :: rest => CountedConstraintWriter.runtime base c (sourceLength rest + remaining) written +
      ConstraintAdvance.runtime (sourceLength rest + remaining + 1 + c.length) (base + c.length) + 1 +
      runtime (base + c.length) rest (remaining + 1 + c.length) (written + (ConstraintWriter.output base c).length)

def body : TM 429 := seq CountedConstraintWriter.machine ConstraintAdvance.machine
def embed (q : Fin 429) : Fin 430 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 430
  | .accept => .running 429
  | .reject => .halted .reject

def machine : TM 430 where
  start := 429
  transition := fun q s =>
    if h : q.val < 429 then
      let tr := body.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match s with
    | .zero => ⟨.running (embed body.start), .mark, .stay⟩
    | .one => ⟨.halted .accept, .one, .stay⟩
    | _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 429) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (body.transition q s).nextState,
        (body.transition q s).write, (body.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem enter (c : LocalConstraints.Constraint) (unread : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start,
      StreamGuard.cursor (false :: (CNFEncoding.clauses c ++ [true, true] ++ unread)) 0 base word capacity left right⟩ 1 =
      ⟨.running (embed body.start), ConstraintWriter.inputTape (CNFEncoding.clauses c ++ [true, true] ++ unread)
        0 base word capacity left right⟩ := rfl

theorem run (s : LocalConstraints.System) (extra : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base s extra.length word.length ∧
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (source s ++ extra) 0 base word (space base s + spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true] ++ extra ++ padding s) 0 (base + LocalConstraints.alternatives s)
          (word ++ output base s) (spare + freed s + 1) ((consumed s).reverse ++ left) right⟩ := by
  induction s generalizing extra base word spare left with
  | nil =>
      refine ⟨1, Nat.le_refl _, ?_⟩
      simp only [source, space, LocalConstraints.alternatives, output, LocalConstraints.compile,
        CNFEncoding.clauses, padding, consumed, freed, List.nil_append, List.append_nil, List.reverse_nil,
        Nat.add_zero, Nat.zero_add]
      rfl
  | cons c s ih =>
      let unread := source s ++ extra
      let nextExtra := extra ++ ConstraintWriter.padding c.length
      let nextLeft := .one :: .one :: (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ .mark :: left)
      obtain ⟨a, ha, ht⟩ := CountedConstraintWriter.run c unread base word (space (base + c.length) s + spare) left right
      obtain ⟨b, hb, hu⟩ := ConstraintAdvance.run (unread ++ ConstraintWriter.padding c.length) (base + c.length)
        (word ++ CNFEncoding.clauses (LocalConstraints.encode base c))
        (space (base + c.length) s + spare + c.length + ConstraintGuard.freed 0 c + 1)
        (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ .mark :: left) right
      obtain ⟨d, hd, hv⟩ := seq_bounded_runs CountedConstraintWriter.machine ConstraintAdvance.machine _ _ _ a b .accept ht hu
      obtain ⟨e, he, hw⟩ := Subroutine.bounded_run body machine embed resume embedded_transition _ _ _ .accept hv
      have hc : space (base + c.length) s + spare + c.length + ConstraintGuard.freed 0 c + 1 =
          space (base + c.length) s + (spare + c.length + ConstraintGuard.freed 0 c) + 1 := by omega
      rw [hc] at hw
      rw [← ConstraintWriter.output_encode] at hw
      obtain ⟨f, hf, hx⟩ := ih nextExtra (base + c.length) (word ++ ConstraintWriter.output base c)
        (spare + c.length + ConstraintGuard.freed 0 c) nextLeft
      have hx' := hx
      simp only [nextExtra, nextLeft, List.append_assoc] at hx'
      have hw' := hw
      simp only [unread, List.append_assoc] at hw'
      have hent := enter c unread base word
        (CountedConstraintWriter.space base c + (space (base + c.length) s + spare) + 2) left right
      simp only [unread, List.append_assoc] at hent
      have hr := chain (chain hent hw') hx'
      have hcap : CountedConstraintWriter.space base c + (space (base + c.length) s + spare) + 2 =
          space base (c :: s) + spare + 1 := by simp only [space]; omega
      rw [hcap] at hr
      refine ⟨1 + e + f, ?_, ?_⟩
      · simp only [unread, nextExtra, List.length_append, ConstraintWriter.padding,
          List.length_cons, List.length_replicate] at ha hb hf
        simp only [runtime, sourceLength, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at *
        omega
      · simpa [source, output_cons, padding, consumed, freed, LocalConstraints.alternatives,
          unread, List.map_append, List.reverse_append, List.append_assoc,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def units (s : LocalConstraints.System) : Nat :=
  LocalConstraints.alternatives s + LocalConstraints.systemWeight s + s.length

theorem units_le_sourceLength (s : LocalConstraints.System) : units s ≤ sourceLength s := by
  induction s with
  | nil => decide
  | cons c s ih =>
      have hc := ConstraintGuard.units_le_sourceLength c
      simp only [ConstraintGuard.units] at hc
      simp only [units, LocalConstraints.alternatives, LocalConstraints.systemWeight, List.length_cons] at *
      rw [sourceLength_cons]
      omega

theorem output_length_le (base : Nat) (s : LocalConstraints.System) (limit : Nat)
    (h : base + LocalConstraints.alternatives s ≤ limit) :
    (output base s).length ≤ sourceLength s +
      (LocalConstraints.alternatives s + LocalConstraints.systemWeight s) * (limit + 5) + 2 * s.length := by
  induction s generalizing base with
  | nil => simp [output, LocalConstraints.compile, CNFEncoding.clauses, LocalConstraints.alternatives, LocalConstraints.systemWeight]
  | cons c s ih =>
      have hb : base + c.length ≤ limit := by simp only [LocalConstraints.alternatives] at h; omega
      have hr := ih (base + c.length) (by simpa only [LocalConstraints.alternatives, Nat.add_assoc] using h)
      have hg := ConstraintGuard.output_length_le_aux base c limit hb
      have hs := SelectorWriter.literals_length_le base c.length
      have hm := Nat.mul_le_mul_left c.length (show base + c.length + 3 ≤ limit + 5 by omega)
      simp only [output_cons, ConstraintWriter.output, SelectorWriter.clause, List.length_append,
        List.length_cons, List.length_nil, sourceLength_cons, LocalConstraints.alternatives,
        LocalConstraints.systemWeight, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      simp only [Nat.add_mul, Nat.mul_add] at hr hg hs hm
      omega

def measure (base : Nat) (s : LocalConstraints.System) (remaining written : Nat) : Nat :=
  3 * sourceLength s + remaining + base + written + (output base s).length + 2

theorem next_measure (base : Nat) (c : LocalConstraints.Constraint) (s : LocalConstraints.System) (remaining written : Nat) :
    measure (base + c.length) s (remaining + 1 + c.length) (written + (ConstraintWriter.output base c).length) ≤
      measure base (c :: s) remaining written := by
  have hc := ConstraintGuard.units_le_sourceLength c
  simp only [ConstraintGuard.units] at hc
  simp only [measure, sourceLength_cons, output_cons, List.length_append]
  omega

def iterationPolynomial : Polynomial := Polynomial.add CountedConstraintWriter.polynomial [13, 2]

theorem iterationPolynomial_eval (n : Nat) :
    iterationPolynomial.eval n = CountedConstraintWriter.polynomial.eval n + (2 * n + 13) := by
  simp [iterationPolynomial, Polynomial.eval_add, Polynomial.eval, Nat.mul_comm, Nat.add_comm]

theorem runtime_uniform (base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : measure base s remaining written ≤ n) : runtime base s remaining written ≤ s.length * iterationPolynomial.eval n + 1 := by
  induction s generalizing base remaining written with
  | nil => simp [runtime]
  | cons c s ih =>
      have hc := ConstraintGuard.units_le_sourceLength c
      simp only [ConstraintGuard.units] at hc
      have hm : 3 * (ConstraintGuard.sourceLength c + 3 + sourceLength s) + remaining + base + written +
          (output base (c :: s)).length + 2 ≤ n := by simpa only [measure, sourceLength_cons] using h
      have hw := CountedConstraintWriter.runtime_le base c (sourceLength s + remaining) written n (by omega)
      have ha : ConstraintAdvance.runtime (sourceLength s + remaining + 1 + c.length) (base + c.length) ≤ 2 * n + 12 := by
        simp only [ConstraintAdvance.runtime]
        omega
      have hr := ih (base + c.length) (remaining + 1 + c.length) (written + (ConstraintWriter.output base c).length)
        (Nat.le_trans (next_measure base c s remaining written) h)
      simp only [runtime, List.length_cons, Nat.add_mul, Nat.one_mul, iterationPolynomial_eval] at *
      omega

theorem measure_le (base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : sourceLength s + remaining + base + written + 2 ≤ n) :
    measure base s remaining written ≤ n * n + 11 * n := by
  have hu := units_le_sourceLength s
  simp only [units] at hu
  have ho := output_length_le base s n (by omega)
  have hp := Nat.mul_le_mul (show LocalConstraints.alternatives s + LocalConstraints.systemWeight s ≤ n by omega)
    (Nat.le_refl (n + 5))
  have he : n * (n + 5) = n * n + 5 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  simp only [measure]
  omega

def polynomial : Polynomial := 1 :: Polynomial.compose iterationPolynomial [0, 11, 1]

theorem polynomial_eval (n : Nat) : polynomial.eval n = n * iterationPolynomial.eval (n * n + 11 * n) + 1 := by
  have he : Polynomial.eval [0, 11, 1] n = n * n + 11 * n := by
    simp [Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  change 1 + n * (Polynomial.compose iterationPolynomial [0, 11, 1]).eval n = _
  rw [Polynomial.eval_compose, he]
  omega

theorem runtime_le (base : Nat) (s : LocalConstraints.System) (remaining written n : Nat)
    (h : sourceLength s + remaining + base + written + 2 ≤ n) : runtime base s remaining written ≤ polynomial.eval n := by
  have hr := runtime_uniform base s remaining written (n * n + 11 * n) (measure_le base s remaining written n h)
  have hu := units_le_sourceLength s
  simp only [units] at hu
  have hp := Nat.mul_le_mul_right (iterationPolynomial.eval (n * n + 11 * n)) (show s.length ≤ n by omega)
  rw [polynomial_eval]
  omega

theorem run_blank_tail (s : LocalConstraints.System) (extra : BitString) (base n : Nat)
    (word : BitString) (left : List Symbol)
    (h : sourceLength s + extra.length + base + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, StreamGuard.cursor (source s ++ extra) 0 base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (StreamGuard.cursor ([true] ++ extra ++ padding s) 0 (base + LocalConstraints.alternatives s)
          (word ++ CNFEncoding.clauses (LocalConstraints.compile base s)) 0 ((consumed s).reverse ++ left) []) := by
  obtain ⟨k, hk, ht⟩ := run s extra base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (StreamGuard.cursor_blank_tail (source s ++ extra) 0 base word (space base s + 0 + 1) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le base s extra.length word.length n h), actual, ha,
    he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.SystemWriter
