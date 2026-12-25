import PNP.Intuitionistic.StreamGuard

/-!
# Traverse a whole encoded term and emit all of its selector guards

The 251-state machine dispatches on actual source tags. Each literal invokes
the stream-aware reader and advances; `00` accepts at the term delimiter.
The full source, unread suffix and selector are preserved. A quantified run
theorem identifies every emitted clause with the checked constraint compiler.
-/

namespace PNP.Intuitionistic.SATArithmetic.TermGuard

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def output (selector : Nat) : LocalConstraints.Term → BitString
  | [] => []
  | l :: rest => GuardWriter.clause selector l.index l.positive ++ output selector rest

theorem output_guards (selector : Nat) (term : LocalConstraints.Term) :
    output selector term = CNFEncoding.clauses (LocalConstraints.guards selector [term]) := by
  induction term with
  | nil => rfl
  | cons l term ih =>
      simp only [output, LocalConstraints.guards, List.map_cons, List.append_nil] at *
      rw [ih]
      simp [GuardWriter.clause, CNFEncoding.clauses, List.append_assoc]

def sourceLength (term : LocalConstraints.Term) : Nat := (CNFEncoding.literals term).length

theorem sourceLength_cons (l : CNF.Literal) (term : LocalConstraints.Term) :
    sourceLength (l :: term) = l.index + 3 + sourceLength term := by
  simp [sourceLength, CNFEncoding.literals, CNFEncoding.literal_length]

theorem length_le_sourceLength (term : LocalConstraints.Term) : term.length ≤ sourceLength term := by
  induction term with
  | nil => exact Nat.le_refl 0
  | cons l term ih => rw [List.length_cons, sourceLength_cons]; omega

theorem output_length (selector : Nat) (term : LocalConstraints.Term) :
    (output selector term).length = sourceLength term + term.length * (selector + 5) := by
  induction term with
  | nil => simp [output, sourceLength, CNFEncoding.literals]
  | cons l term ih =>
      simp only [output, List.length_append, GuardWriter.clause_length, ih, sourceLength_cons,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def space (selector : Nat) : LocalConstraints.Term → Nat
  | [] => 0
  | l :: rest => 2 * l.index + selector + 8 + space selector rest

theorem space_eq (selector : Nat) (term : LocalConstraints.Term) :
    space selector term = 2 * sourceLength term + term.length * (selector + 2) := by
  induction term with
  | nil => simp [space, sourceLength, CNFEncoding.literals]
  | cons l term ih =>
      simp only [space, ih, sourceLength_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def freed (old : Nat) : LocalConstraints.Term → Nat
  | [] => 0
  | l :: rest => old + freed l.index rest

def finalIndex (old : Nat) : LocalConstraints.Term → Nat
  | [] => old
  | l :: rest => finalIndex l.index rest

def runtime (selector old : Nat) (term : LocalConstraints.Term) (remaining written : Nat) : Nat :=
  match term with
  | [] => 2
  | l :: rest => StreamGuard.stepRuntime l.index (sourceLength rest + 2 + remaining) selector old written + 2 +
      runtime selector l.index rest remaining (written + (GuardWriter.clause selector l.index l.positive).length)

def embed (q : Fin 248) : Fin 251 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 251
  | .accept => .running 248
  | .reject => .halted .reject

def machine : TM 251 where
  start := 248
  transition := fun q s =>
    if h : q.val < 248 then
      let tr := StreamGuard.advancing.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 248, .zero => ⟨.running 249, .zero, .right⟩
    | 248, .one => ⟨.running 250, .one, .right⟩
    | 249, .zero => ⟨.halted .accept, .zero, .left⟩
    | 249, .one => ⟨.running (embed StreamGuard.advancing.start), .one, .left⟩
    | 250, .zero => ⟨.running (embed StreamGuard.advancing.start), .zero, .left⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 248) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (StreamGuard.advancing.transition q s).nextState,
        (StreamGuard.advancing.transition q s).write, (StreamGuard.advancing.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem enter (l : CNF.Literal) (unread : BitString) (selector old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start,
      StreamGuard.cursor (CNFEncoding.literal l ++ unread) selector old word capacity left right⟩ 2 =
      ⟨.running (embed StreamGuard.advancing.start),
        StreamGuard.cursor (CNFEncoding.literal l ++ unread) selector old word capacity left right⟩ := by
  rcases l with ⟨index, positive⟩
  cases positive <;> rfl

theorem finish (unread : BitString) (selector old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start,
      StreamGuard.cursor ([false, false] ++ unread) selector old word capacity left right⟩ 2 =
      ⟨.halted .accept, StreamGuard.cursor ([false, false] ++ unread) selector old word capacity left right⟩ := rfl

theorem run (term : LocalConstraints.Term) (unread : BitString) (selector old : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime selector old term unread.length word.length ∧
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) selector old word
          (space selector term + spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([false, false] ++ unread) selector (finalIndex old term)
          (word ++ output selector term) (spare + freed old term + 1)
          (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) right⟩ := by
  induction term generalizing old word spare left with
  | nil =>
      refine ⟨2, Nat.le_refl _, ?_⟩
      simpa [CNFEncoding.literals, space, finalIndex, freed, output] using
        finish unread selector old word (spare + 1) left right
  | cons l term ih =>
      let remaining := CNFEncoding.literals term ++ [false, false] ++ unread
      let nextLeft := ((CNFEncoding.literal l).map bitToSymbol).reverse ++ left
      obtain ⟨a, ha, ht⟩ := StreamGuard.step_run l remaining selector old word (space selector term + spare) left right
      obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run StreamGuard.advancing machine embed resume embedded_transition _ _ _ .accept ht
      have hc : space selector term + spare + old + 1 = space selector term + (spare + old) + 1 := by omega
      rw [hc] at hu
      obtain ⟨c, hd, hv⟩ := ih l.index (word ++ GuardWriter.clause selector l.index l.positive) (spare + old) nextLeft
      have hr := chain (chain (enter l remaining selector old word
        (2 * l.index + selector + 8 + (space selector term + spare) + 1) left right) hu) hv
      refine ⟨2 + b + c, ?_, ?_⟩
      · have hlen : remaining.length = sourceLength term + 2 + unread.length := by
          simp only [remaining, sourceLength, List.length_append, List.length_cons, List.length_nil]
        rw [hlen] at ha
        simp only [List.length_append] at hd
        simp only [runtime]
        omega
      · simpa only [space, output, finalIndex, freed, CNFEncoding.literals, List.map_append,
          List.reverse_append, List.append_assoc, Nat.add_assoc, remaining, nextLeft] using hr

def measure (selector old : Nat) (term : LocalConstraints.Term) (remaining written : Nat) : Nat :=
  3 * sourceLength term + remaining + selector + old + written + (output selector term).length + 2

theorem step_measure (selector old : Nat) (l : CNF.Literal) (term : LocalConstraints.Term) (remaining written : Nat) :
    l.index + (sourceLength term + 2 + remaining) + selector + old + written ≤
      measure selector old (l :: term) remaining written := by
  simp only [measure, sourceLength_cons]
  omega

theorem next_measure (selector old : Nat) (l : CNF.Literal) (term : LocalConstraints.Term) (remaining written : Nat) :
    measure selector l.index term remaining (written + (GuardWriter.clause selector l.index l.positive).length) ≤
      measure selector old (l :: term) remaining written := by
  simp only [measure, sourceLength_cons, output, List.length_append]
  omega

theorem runtime_uniform (selector old : Nat) (term : LocalConstraints.Term) (remaining written n : Nat)
    (h : measure selector old term remaining written ≤ n) :
    runtime selector old term remaining written ≤ term.length * (StreamGuard.stepPolynomial.eval n + 2) + 2 := by
  induction term generalizing old written with
  | nil => simp [runtime]
  | cons l term ih =>
      have hs := StreamGuard.stepRuntime_le l.index (sourceLength term + 2 + remaining) selector old written n
        (Nat.le_trans (step_measure selector old l term remaining written) h)
      have hr := ih l.index (written + (GuardWriter.clause selector l.index l.positive).length)
        (Nat.le_trans (next_measure selector old l term remaining written) h)
      simp only [runtime, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem measure_le (selector old : Nat) (term : LocalConstraints.Term) (remaining written n : Nat)
    (h : sourceLength term + remaining + selector + old + written + 2 ≤ n) :
    measure selector old term remaining written ≤ n * n + 9 * n := by
  have hc := length_le_sourceLength term
  have hp := Nat.mul_le_mul (show term.length ≤ n by omega) (show selector + 5 ≤ n + 5 by omega)
  have he : n * (n + 5) = n * n + 5 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [measure, output_length]
  omega

def polynomial : Polynomial := [2, 188, 837, 1227, 252, 14]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n * (StreamGuard.stepPolynomial.eval (n * n + 9 * n) + 2) + 2 := by
  simp only [polynomial, StreamGuard.stepPolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem runtime_le (selector old : Nat) (term : LocalConstraints.Term) (remaining written n : Nat)
    (h : sourceLength term + remaining + selector + old + written + 2 ≤ n) :
    runtime selector old term remaining written ≤ polynomial.eval n := by
  have hr := runtime_uniform selector old term remaining written (n * n + 9 * n)
    (measure_le selector old term remaining written n h)
  have hc := length_le_sourceLength term
  have hp := Nat.mul_le_mul_right (StreamGuard.stepPolynomial.eval (n * n + 9 * n) + 2)
    (show term.length ≤ n by omega)
  rw [polynomial_eval]
  omega

theorem polynomial_run (term : LocalConstraints.Term) (unread : BitString) (selector old n : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol)
    (h : sourceLength term + unread.length + selector + old + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) selector old word
          (space selector term + spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor ([false, false] ++ unread) selector (finalIndex old term)
          (word ++ output selector term) (spare + freed old term + 1)
          (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) right⟩ := by
  obtain ⟨k, hk, ht⟩ := run term unread selector old word spare left right
  exact ⟨k, Nat.le_trans hk (runtime_le selector old term unread.length word.length n h), ht⟩

theorem run_blank_tail (term : LocalConstraints.Term) (unread : BitString) (selector old n : Nat) (word : BitString)
    (left : List Symbol) (h : sourceLength term + unread.length + selector + old + word.length + 2 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) selector old word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ PNP.TM.Tape.TapeEquiv actual
        (StreamGuard.cursor ([false, false] ++ unread) selector (finalIndex old term)
          (word ++ output selector term) 0 (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) []) := by
  obtain ⟨k, hk, ht⟩ := polynomial_run term unread selector old n word 0 left [] h
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (StreamGuard.cursor_blank_tail (CNFEncoding.literals term ++ [false, false] ++ unread)
      selector old word (space selector term + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.TermGuard
