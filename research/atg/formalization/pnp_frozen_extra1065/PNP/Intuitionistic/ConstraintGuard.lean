import PNP.Intuitionistic.TermStep

/-!
# Traverse a complete constraint and emit its guards

The 293-state machine reads frozen term/literal tags from the binary source,
invokes the actual term step for every alternative (including empty ones),
and accepts at `11`. Each alternative advances the selector exactly once.
The quantified run identifies the entire guard output with `LocalConstraints`.
The selector clause itself and the outer system controller remain separate.
-/

namespace PNP.Intuitionistic.SATArithmetic.ConstraintGuard

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def output (base : Nat) : LocalConstraints.Constraint → BitString
  | [] => []
  | term :: rest => TermGuard.output base term ++ output (base + 1) rest

theorem output_guards (base : Nat) (c : LocalConstraints.Constraint) :
    output base c = CNFEncoding.clauses (LocalConstraints.guards base c) := by
  induction c generalizing base with
  | nil => rfl
  | cons term c ih =>
      simp [output, TermGuard.output_guards, LocalConstraints.guards, CNFEncoding.clauses_append, ih]

def sourceLength (c : LocalConstraints.Constraint) : Nat := (CNFEncoding.clauses c).length

theorem sourceLength_cons (term : LocalConstraints.Term) (c : LocalConstraints.Constraint) :
    sourceLength (term :: c) = TermGuard.sourceLength term + 2 + sourceLength c := by
  simp [sourceLength, TermGuard.sourceLength, CNFEncoding.clauses]
  omega

def units (c : LocalConstraints.Constraint) : Nat := LocalConstraints.weight c + c.length

theorem units_cons (term : LocalConstraints.Term) (c : LocalConstraints.Constraint) :
    units (term :: c) = term.length + 1 + units c := by
  simp only [units, LocalConstraints.weight, List.length_cons]
  omega

theorem units_le_sourceLength (c : LocalConstraints.Constraint) : units c ≤ sourceLength c := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons term c ih =>
      have ht := TermGuard.length_le_sourceLength term
      rw [units_cons, sourceLength_cons]
      omega

theorem output_length_le_aux (base : Nat) (c : LocalConstraints.Constraint) (limit : Nat)
    (h : base + c.length ≤ limit) :
    (output base c).length ≤ sourceLength c + LocalConstraints.weight c * (limit + 5) := by
  induction c generalizing base with
  | nil => simp [output, sourceLength, CNFEncoding.clauses, LocalConstraints.weight]
  | cons term c ih =>
      have hr := ih (base + 1) (by simp only [List.length_cons] at h; omega)
      have ht := Nat.mul_le_mul_left term.length (show base + 5 ≤ limit + 5 by omega)
      simp only [output, List.length_append, TermGuard.output_length, sourceLength_cons, LocalConstraints.weight, Nat.add_mul]
      omega

theorem output_length_le (base : Nat) (c : LocalConstraints.Constraint) :
    (output base c).length ≤ sourceLength c + LocalConstraints.weight c * (base + c.length + 5) :=
  output_length_le_aux base c (base + c.length) (Nat.le_refl _)

def space (base : Nat) : LocalConstraints.Constraint → Nat
  | [] => 0
  | term :: rest => TermGuard.space base term + 1 + space (base + 1) rest

def freed (old : Nat) : LocalConstraints.Constraint → Nat
  | [] => 0
  | term :: rest => TermStep.credit old term + freed 0 rest

def finalIndex (old : Nat) : LocalConstraints.Constraint → Nat
  | [] => old
  | _ :: rest => finalIndex 0 rest

theorem finalIndex_zero (c : LocalConstraints.Constraint) : finalIndex 0 c = 0 := by
  induction c with
  | nil => rfl
  | cons term c ih => exact ih

theorem finalIndex_cons (old : Nat) (term : LocalConstraints.Term) (c : LocalConstraints.Constraint) :
    finalIndex old (term :: c) = 0 := finalIndex_zero c

def runtime (base old : Nat) (c : LocalConstraints.Constraint) (remaining written : Nat) : Nat :=
  match c with
  | [] => 2
  | term :: rest => TermStep.runtime base old term (sourceLength rest + 2 + remaining) written + 2 +
      runtime (base + 1) 0 rest remaining (written + (TermGuard.output base term).length)

def embed (q : Fin 290) : Fin 293 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 293
  | .accept => .running 290
  | .reject => .halted .reject

def machine : TM 293 where
  start := 290
  transition := fun q s =>
    if h : q.val < 290 then
      let tr := TermStep.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 290, .zero => ⟨.running 291, .zero, .right⟩
    | 290, .one => ⟨.running 292, .one, .right⟩
    | 291, .zero => ⟨.running (embed TermStep.machine.start), .zero, .left⟩
    | 291, .one => ⟨.running (embed TermStep.machine.start), .one, .left⟩
    | 292, .zero => ⟨.running (embed TermStep.machine.start), .zero, .left⟩
    | 292, .one => ⟨.halted .accept, .one, .left⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 290) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (TermStep.machine.transition q s).nextState,
        (TermStep.machine.transition q s).write, (TermStep.machine.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem enter (term : LocalConstraints.Term) (unread : BitString) (base old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start,
      StreamGuard.cursor (TermStep.encoding term ++ unread) base old word capacity left right⟩ 2 =
      ⟨.running (embed TermStep.machine.start),
        StreamGuard.cursor (TermStep.encoding term ++ unread) base old word capacity left right⟩ := by
  cases term with
  | nil => rfl
  | cons l term => rcases l with ⟨index, positive⟩; cases positive <;> rfl

theorem finish (unread : BitString) (base old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start, StreamGuard.cursor ([true, true] ++ unread) base old word capacity left right⟩ 2 =
      ⟨.halted .accept, StreamGuard.cursor ([true, true] ++ unread) base old word capacity left right⟩ := rfl

theorem run (c : LocalConstraints.Constraint) (unread : BitString) (base old : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base old c unread.length word.length ∧
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (CNFEncoding.clauses c ++ [true, true] ++ unread) base old word
          (space base c + spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([true, true] ++ unread) (base + c.length) (finalIndex old c)
          (word ++ output base c) (spare + freed old c + 1)
          (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ left) right⟩ := by
  induction c generalizing base old word spare left with
  | nil =>
      refine ⟨2, Nat.le_refl _, ?_⟩
      simpa [CNFEncoding.clauses, space, finalIndex, freed, output] using finish unread base old word (spare + 1) left right
  | cons term c ih =>
      let remaining := CNFEncoding.clauses c ++ [true, true] ++ unread
      let nextLeft := ((TermStep.encoding term).map bitToSymbol).reverse ++ left
      obtain ⟨a, ha, ht⟩ := TermStep.run term remaining base old word (space (base + 1) c + spare) left right
      obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run TermStep.machine machine embed resume embedded_transition _ _ _ .accept ht
      have hc : space (base + 1) c + spare + TermStep.credit old term + 1 = space (base + 1) c + (spare + TermStep.credit old term) + 1 := by omega
      rw [hc] at hu
      obtain ⟨d, hd, hv⟩ := ih (base + 1) 0 (word ++ TermGuard.output base term) (spare + TermStep.credit old term) nextLeft
      have hr := chain (chain (enter term remaining base old word
        (TermGuard.space base term + (space (base + 1) c + spare) + 2) left right) hu) hv
      have hstartcap : TermGuard.space base term + (space (base + 1) c + spare) + 2 =
          space base (term :: c) + spare + 1 := by simp only [space]; omega
      rw [hstartcap] at hr
      refine ⟨2 + b + d, ?_, ?_⟩
      · have hlen : remaining.length = sourceLength c + 2 + unread.length := by
          simp only [remaining, sourceLength, List.length_append, List.length_cons, List.length_nil]
        rw [hlen] at ha
        simp only [List.length_append] at hd
        simp only [runtime]
        omega
      · simpa only [space, output, finalIndex, freed, CNFEncoding.clauses, TermStep.encoding, List.map_append,
          List.reverse_append, List.append_assoc, List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          remaining, nextLeft] using hr

def measure (base old : Nat) (c : LocalConstraints.Constraint) (remaining written : Nat) : Nat :=
  4 * sourceLength c + remaining + base + old + written + (output base c).length + 2

theorem term_measure (base old : Nat) (term : LocalConstraints.Term) (c : LocalConstraints.Constraint) (remaining written : Nat) :
    TermGuard.measure base old term (sourceLength c + 2 + remaining) written ≤ measure base old (term :: c) remaining written := by
  simp only [TermGuard.measure, measure, sourceLength_cons, output, List.length_append]
  omega

theorem advance_measure (base old : Nat) (term : LocalConstraints.Term) (c : LocalConstraints.Constraint) (remaining written : Nat) :
    sourceLength c + 2 + remaining + base + TermGuard.finalIndex old term + (written + (TermGuard.output base term).length) ≤
      measure base old (term :: c) remaining written := by
  have ht := TermStep.finalIndex_le old term
  simp only [measure, sourceLength_cons, output, List.length_append]
  omega

theorem next_measure (base old : Nat) (term : LocalConstraints.Term) (c : LocalConstraints.Constraint) (remaining written : Nat) :
    measure (base + 1) 0 c remaining (written + (TermGuard.output base term).length) ≤ measure base old (term :: c) remaining written := by
  simp only [measure, sourceLength_cons, output, List.length_append]
  omega

def iterationPolynomial : Polynomial := [219, 112, 18]

theorem iterationPolynomial_eval (n : Nat) :
    iterationPolynomial.eval n = StreamGuard.stepPolynomial.eval n + TermAdvance.polynomial.eval n + 4 := by
  simp only [iterationPolynomial, StreamGuard.stepPolynomial, TermAdvance.polynomial, Polynomial.eval,
    Nat.mul_add]
  simp only [← Nat.mul_assoc]
  omega

theorem runtime_uniform (base old : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : measure base old c remaining written ≤ n) :
    runtime base old c remaining written ≤ units c * iterationPolynomial.eval n + 2 := by
  induction c generalizing base old written with
  | nil => simp [runtime, units, LocalConstraints.weight]
  | cons term c ih =>
      have ht := TermGuard.runtime_uniform base old term (sourceLength c + 2 + remaining) written n
        (Nat.le_trans (term_measure base old term c remaining written) h)
      have ha := TermAdvance.runtime_le (sourceLength c + 2 + remaining) base (TermGuard.finalIndex old term)
        (written + (TermGuard.output base term).length) n (Nat.le_trans (advance_measure base old term c remaining written) h)
      have hr := ih (base + 1) 0 (written + (TermGuard.output base term).length)
        (Nat.le_trans (next_measure base old term c remaining written) h)
      have hp := Nat.mul_le_mul_left term.length
        (show StreamGuard.stepPolynomial.eval n + 2 ≤ iterationPolynomial.eval n by rw [iterationPolynomial_eval]; omega)
      have hb : TermAdvance.polynomial.eval n + 4 ≤ iterationPolynomial.eval n := by rw [iterationPolynomial_eval]; omega
      simp only [runtime, TermStep.runtime, units_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem measure_le (base old : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : sourceLength c + remaining + base + old + written + 2 ≤ n) : measure base old c remaining written ≤ n * n + 10 * n := by
  have hu := units_le_sourceLength c
  simp only [units] at hu
  have ho := output_length_le base c
  have hp := Nat.mul_le_mul (show LocalConstraints.weight c ≤ n by omega) (show base + c.length + 5 ≤ n + 5 by omega)
  have he : n * (n + 5) = n * n + 5 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [measure]
  omega

def polynomial : Polynomial := [2, 219, 1120, 1912, 360, 18]

theorem polynomial_eval (n : Nat) : polynomial.eval n = n * iterationPolynomial.eval (n * n + 10 * n) + 2 := by
  simp only [polynomial, iterationPolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem runtime_le (base old : Nat) (c : LocalConstraints.Constraint) (remaining written n : Nat)
    (h : sourceLength c + remaining + base + old + written + 2 ≤ n) : runtime base old c remaining written ≤ polynomial.eval n := by
  have hr := runtime_uniform base old c remaining written (n * n + 10 * n) (measure_le base old c remaining written n h)
  have hu := units_le_sourceLength c
  have hp := Nat.mul_le_mul_right (iterationPolynomial.eval (n * n + 10 * n)) (show units c ≤ n by omega)
  rw [polynomial_eval]
  omega

theorem run_blank_tail (c : LocalConstraints.Constraint) (unread : BitString) (base old n : Nat) (word : BitString)
    (left : List Symbol) (h : sourceLength c + unread.length + base + old + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (CNFEncoding.clauses c ++ [true, true] ++ unread) base old word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ PNP.TM.Tape.TapeEquiv actual
        (StreamGuard.cursor ([true, true] ++ unread) (base + c.length) (finalIndex old c)
          (word ++ output base c) 0 (((CNFEncoding.clauses c).map bitToSymbol).reverse ++ left) []) := by
  obtain ⟨k, hk, ht⟩ := run c unread base old word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (StreamGuard.cursor_blank_tail (CNFEncoding.clauses c ++ [true, true] ++ unread)
      base old word (space base c + 0 + 1) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le base old c unread.length word.length n h), actual, ha,
    he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.ConstraintGuard
