import PNP.Intuitionistic.LiteralStep
import PNP.TM.BinarySpan
import PNP.TM.RemoteAdd
import PNP.TM.FramedOutputEquiv

/-! Convert a binary assignment word into signed literals at consecutive
indices. Both literal signs use actual transition tables. Source bits are
temporarily marked, then restored as the source cursor advances. -/

namespace PNP.Intuitionistic.SATArithmetic.BitLiteralStream

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def cursor (values : BitString) (base : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  fromRight left (values.map bitToSymbol ++ .mark :: RemoteAdd.suffix base word capacity right)

def prepare (positive : Bool) : TM 1 where
  start := 0
  transition := fun _ s => if s = bitToSymbol positive then ⟨.halted .accept, .mark, .stay⟩
    else ⟨.halted .reject, s, .stay⟩
def restore (positive : Bool) : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, bitToSymbol positive, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩
def back (positive : Bool) : TM 3 := seq BinarySpan.outward (restore positive)
def writeLiteral (positive : Bool) : TM 35 := seq (LiteralStep.machine positive) (back positive)
def seek (positive : Bool) : TM 37 := seq BinarySpan.inward (writeLiteral positive)
def branch (positive : Bool) : TM 38 := seq (prepare positive) (seek positive)

theorem branch_run (positive : Bool) (values : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k + 1 ≤ LiteralStep.runtime base word.length + 2 * values.length + 7 ∧
      steps (branch positive) ⟨.running (branch positive).start,
        cursor (positive :: values) base word (base + 4 + spare + 1) left right⟩ k =
        ⟨.halted .accept, cursor values (base + 1) (word ++ CNFEncoding.literal ⟨base, positive⟩)
          (spare + 1) (bitToSymbol positive :: left) right⟩ := by
  let output := word ++ CNFEncoding.literal ⟨base, positive⟩
  have hrestore : steps (restore positive) ⟨.running (restore positive).start,
      BinarySpan.tape values (RemoteAdd.suffix (base + 1) output (spare + 1) right) left⟩ 1 =
      ⟨.halted .accept, cursor values (base + 1) output (spare + 1) (bitToSymbol positive :: left) right⟩ := by
    cases values <;> rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs BinarySpan.outward (restore positive) _ _ _ (values.length + 2) 1 .accept
    (BinarySpan.outward_run values (RemoteAdd.suffix (base + 1) output (spare + 1) right) left) hrestore
  obtain ⟨b, hb, hu⟩ := LiteralStep.run positive base word spare (BinarySpan.frame values left) right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs (LiteralStep.machine positive) (back positive) _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs BinarySpan.inward (writeLiteral positive) _ _ _ (values.length + 2) c .accept
    (BinarySpan.inward_run values (RemoteAdd.suffix base word (base + 4 + spare + 1) right) left) hv
  have hprepare : steps (prepare positive) ⟨.running (prepare positive).start,
      cursor (positive :: values) base word (base + 4 + spare + 1) left right⟩ 1 =
      ⟨.halted .accept, BinarySpan.tape values (RemoteAdd.suffix base word (base + 4 + spare + 1) right) left⟩ := by
    cases positive <;> rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (prepare positive) (seek positive) _ _ _ 1 d .accept hprepare hw
  exact ⟨k, by omega, hr⟩

def embed (positive : Bool) (q : Fin 38) : Fin 77 :=
  if positive then ⟨38 + q.val, by omega⟩ else ⟨q.val, by omega⟩
def resume : HaltState → MachineState 77
  | .accept => .running 76
  | .reject => .halted .reject
def machine : TM 77 where
  start := 76
  transition := fun q s =>
    if h : q.val < 38 then
      let tr := (branch false).transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState (embed false) resume tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 76 then
      let tr := (branch true).transition ⟨q.val - 38, by omega⟩ s
      ⟨Subroutine.mapState (embed true) resume tr.nextState, tr.write, tr.move⟩
    else match s with
      | .zero => ⟨.running (embed false (branch false).start), .zero, .stay⟩
      | .one => ⟨.running (embed true (branch true).start), .one, .stay⟩
      | .mark => ⟨.halted .accept, .mark, .stay⟩
      | _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (positive : Bool) (q : Fin 38) (s : Symbol) :
    machine.transition (embed positive q) s =
      ⟨Subroutine.mapState (embed positive) resume ((branch positive).transition q s).nextState,
        ((branch positive).transition q s).write, ((branch positive).transition q s).move⟩ := by
  cases positive
  · simp [machine, embed, q.isLt]
  · simp [machine, embed, show ¬ 38 + q.val < 38 by omega, show 38 + q.val < 76 by omega]

theorem step_run (positive : Bool) (values : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ LiteralStep.runtime base word.length + 2 * values.length + 7 ∧
      steps machine ⟨.running machine.start, cursor (positive :: values) base word (base + 4 + spare + 1) left right⟩ k =
        ⟨.running machine.start, cursor values (base + 1) (word ++ CNFEncoding.literal ⟨base, positive⟩)
          (spare + 1) (bitToSymbol positive :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := branch_run positive values base word spare left right
  obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run (branch positive) machine (embed positive) resume
    (embedded_transition positive) _ _ _ .accept ht
  have hs : steps machine ⟨.running machine.start,
      cursor (positive :: values) base word (base + 4 + spare + 1) left right⟩ 1 =
      ⟨.running (embed positive (branch positive).start), cursor (positive :: values) base word (base + 4 + spare + 1) left right⟩ := by
    cases positive <;> rfl
  exact ⟨1 + b, by omega, chain hs hu⟩

def literals (base : Nat) : BitString → CNF.Clause
  | [] => []
  | positive :: rest => ⟨base, positive⟩ :: literals (base + 1) rest
def bits (base : Nat) (values : BitString) : BitString := CNFEncoding.literals (literals base values)
def space (base : Nat) (values : BitString) : Nat := (bits base values).length + values.length
def runtime (base : Nat) : BitString → Nat → Nat
  | [], _ => 1
  | positive :: rest, written => LiteralStep.runtime base written + 2 * rest.length + 7 +
      runtime (base + 1) rest (written + (CNFEncoding.literal ⟨base, positive⟩).length)

theorem bits_cons (positive : Bool) (values : BitString) (base : Nat) :
    bits base (positive :: values) = CNFEncoding.literal ⟨base, positive⟩ ++ bits (base + 1) values := rfl

theorem space_cons (positive : Bool) (values : BitString) (base : Nat) :
    space base (positive :: values) = base + 4 + space (base + 1) values := by
  simp only [space, bits_cons, List.length_append, CNFEncoding.literal_length, List.length_cons]
  omega

theorem run (values : BitString) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base values word.length ∧
      steps machine ⟨.running machine.start, cursor values base word (space base values + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (base + values.length) (word ++ bits base values)
          (spare + 1) ((values.map bitToSymbol).reverse ++ left) right⟩ := by
  induction values generalizing base word left with
  | nil => exact ⟨1, Nat.le_refl _, by simp only [space, bits, literals, CNFEncoding.literals,
      List.length_nil, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil, Nat.add_zero, Nat.zero_add]; rfl⟩
  | cons positive values ih =>
      obtain ⟨a, ha, ht⟩ := step_run positive values base word (space (base + 1) values + spare) left right
      obtain ⟨b, hb, hu⟩ := ih (base + 1) (word ++ CNFEncoding.literal ⟨base, positive⟩) (bitToSymbol positive :: left)
      refine ⟨a + b, ?_, ?_⟩
      · simp only [runtime, List.length_append] at *; omega
      · have hr := chain ht hu
        simpa only [space_cons, bits_cons, List.length_cons, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

theorem literals_range (base count : Nat) (values : Nat → Bool) :
    literals base ((List.range count).map values) =
      (List.range count).map (fun j => (⟨base + j, values j⟩ : CNF.Literal)) := by
  induction count generalizing base values with
  | zero => rfl
  | succ count ih =>
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, literals, Function.comp_def, Nat.add_zero]
      rw [ih]
      simp only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_comm]

theorem bits_length_le (values : BitString) (base : Nat) :
    (bits base values).length ≤ values.length * (base + values.length + 3) := by
  induction values generalizing base with
  | nil => simp [bits, literals, CNFEncoding.literals]
  | cons positive values ih =>
      have hi := ih (base + 1)
      have he : base + 1 + values.length + 3 = base + (values.length + 1) + 3 := by omega
      rw [he] at hi
      simp only [bits_cons, List.length_append, CNFEncoding.literal_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem runtime_uniform (values : BitString) (base written indexLimit outputLimit : Nat)
    (hi : base + values.length ≤ indexLimit) (ho : written + (bits base values).length ≤ outputLimit) :
    runtime base values written ≤ values.length * (LiteralStep.runtime indexLimit outputLimit + 2 * values.length + 7) + 1 := by
  induction values generalizing base written with
  | nil => simp [runtime]
  | cons positive values ih =>
      have hstep := LiteralStep.runtime_mono (show base ≤ indexLimit by omega) (show written ≤ outputLimit by omega)
      have hlen : (bits base (positive :: values)).length = (CNFEncoding.literal ⟨base, positive⟩).length + (bits (base + 1) values).length := by
        rw [bits_cons, List.length_append]
      have hr := ih (base + 1) (written + (CNFEncoding.literal ⟨base, positive⟩).length)
        (by simp only [List.length_cons] at hi; omega) (by omega)
      have hm := Nat.mul_le_mul_left values.length
        (show LiteralStep.runtime indexLimit outputLimit + 2 * values.length + 7 ≤
          LiteralStep.runtime indexLimit outputLimit + 2 * (values.length + 1) + 7 by omega)
      simp only [runtime, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def sizePolynomial : Polynomial := [1, 5, 1]
def bodyPolynomial : Polynomial := [39, 28, 4]
def polynomial : Polynomial := 1 :: Polynomial.add (Polynomial.compose bodyPolynomial sizePolynomial) [7, 2]

theorem sizePolynomial_eval (n : Nat) : sizePolynomial.eval n = n * n + 5 * n + 1 := by
  simp [sizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem bodyPolynomial_eval (n : Nat) : bodyPolynomial.eval n = LiteralStep.runtime n n := by
  have he : n * (n * 4) = 4 * (n * n) := by simp [Nat.mul_comm, Nat.mul_assoc]
  simp only [bodyPolynomial, Polynomial.eval, LiteralStep.runtime, Nat.mul_zero, Nat.add_zero,
    Nat.mul_add, Nat.mul_assoc, he]
  omega

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n * (LiteralStep.runtime (sizePolynomial.eval n) (sizePolynomial.eval n) + 2 * n + 7) + 1 := by
  simp [polynomial, Polynomial.eval_add, Polynomial.eval_compose, bodyPolynomial_eval, Polynomial.eval,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem runtime_le (values : BitString) (base written n : Nat) (h : base + values.length + written ≤ n) :
    runtime base values written ≤ polynomial.eval n := by
  have hl := bits_length_le values base
  have hp := Nat.mul_le_mul (show values.length ≤ n by omega) (show base + values.length + 3 ≤ n + 3 by omega)
  have he : n * (n + 3) = n * n + 3 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  have hsize := sizePolynomial_eval n
  have hu := runtime_uniform values base written (sizePolynomial.eval n) (sizePolynomial.eval n) (by omega) (by omega)
  have hm := Nat.mul_le_mul (show values.length ≤ n by omega)
    (show LiteralStep.runtime (sizePolynomial.eval n) (sizePolynomial.eval n) + 2 * values.length + 7 ≤
      LiteralStep.runtime (sizePolynomial.eval n) (sizePolynomial.eval n) + 2 * n + 7 by omega)
  rw [polynomial_eval]
  omega

theorem cursor_blank_tail (values : BitString) (base : Nat) (word : BitString) (capacity : Nat) (left : List Symbol) :
    TapeEquiv (cursor values base word capacity left []) (cursor values base word 0 left []) := by
  cases values with
  | nil => exact layout_blank_tail base word capacity left
  | cons b values =>
      refine ⟨rfl, ListEquiv.refl _, ?_⟩
      have ht := trailing_blanks_equiv (values.map bitToSymbol ++ .mark ::
        (List.replicate base .one ++ .mark :: word.map bitToSymbol)) capacity
      simpa [cursor, RemoteAdd.suffix, fromRight, List.append_assoc] using ht

theorem run_blank_tail (values : BitString) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base values word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, cursor values base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (base + values.length) (word ++ bits base values) 0 ((values.map bitToSymbol).reverse ++ left) []) := by
  obtain ⟨k, hk, ht⟩ := run values base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (cursor_blank_tail _ _ _ (space base values + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.BitLiteralStream
