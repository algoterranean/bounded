import PNP.Intuitionistic.LiteralFieldSource

/-! A compiled writer for a fixed positive-literal tuple. All indices survive
and the outer anchor is restored. The transition writer uses exactly six
indices, so neither the control size nor recursion depth depends on input. -/
namespace PNP.Intuitionistic.SATArithmetic.PositiveTermSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems
open UnaryFieldOutput

def size : Nat → Nat
  | 0 => 32
  | depth+1 => LiteralFieldSource.size depth+(size depth+2)

def machine : (depth : Nat) → TM (size depth)
  | 0 => seq (LiteralWriter.machine true) (pair false false)
  | depth+1 => seq (LiteralFieldSource.machine depth true) (seq (machine depth) outward)

def bits : List Nat → Nat → BitString
  | [], base => CNFEncoding.literal ⟨base,true⟩ ++ [false,false]
  | count :: fields, base => CNFEncoding.literal ⟨count,true⟩ ++ bits fields base

theorem source_eq (fields : List Nat) (base : Nat) :
    bits fields base = CNFEncoding.literals ((fields ++ [base]).map fun i => ⟨i,true⟩) ++ [false,false] := by
  induction fields with
  | nil => simp [bits, CNFEncoding.literals]
  | cons count fields ih => simp only [bits, ih, List.cons_append, List.map_cons, CNFEncoding.literals, List.append_assoc]

theorem bits_length (fields : List Nat) (base : Nat) :
    (bits fields base).length = fields.sum+base+3*fields.length+5 := by
  induction fields with
  | nil => simp [bits, CNFEncoding.literal_length]
  | cons count fields ih =>
      simp only [bits, List.length_append, CNFEncoding.literal_length, ih, List.sum_cons, List.length_cons]
      omega

def bodyPolynomial : Polynomial := [48,24,4]

theorem bodyPolynomial_eval (n : Nat) : bodyPolynomial.eval n = 4*n*n+24*n+48 := by
  simp [bodyPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

def measure (fields : List Nat) (base written : Nat) : Nat := 2*fields.sum+2*base+written+4*fields.length+5
def runtime (fields : List Nat) (base written : Nat) : Nat :=
  (fields.length+1)*(bodyPolynomial.eval (measure fields base written)+measure fields base written+2)

theorem single_run (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) (n : Nat)
    (h : base+word.length ≤ n) :
    ∃ k, k ≤ bodyPolynomial.eval n ∧
      steps (machine 0) ⟨.running (machine 0).start, layout base word (base+5+spare) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ bits [] base) spare left right⟩ := by
  obtain ⟨a, ha, ht⟩ := pair_run false false base (word ++ CNFEncoding.literal ⟨base,true⟩) spare left right
  obtain ⟨b, hb, hu⟩ := LiteralWriter.run true base word (spare+2) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (LiteralWriter.machine true) (pair false false) _ _ _ b a .accept hu ht
  refine ⟨k, ?_, ?_⟩
  · have hp := LiteralWriter.runtime_le base word.length n h
    simp only [List.length_append, CNFEncoding.literal_length] at ha
    rw [LiteralWriter.polynomial_eval] at hp
    rw [bodyPolynomial_eval]
    simp only [Nat.mul_assoc] at hp ⊢
    omega
  · simpa only [bits, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem run_bounded (fields : List Nat) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol)
    (n : Nat) (h : measure fields base word.length ≤ n) :
    ∃ k, k ≤ (fields.length+1)*(bodyPolynomial.eval n+n+2) ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape fields base word ((bits fields base).length+spare) left right⟩ k =
        ⟨.halted .accept, tape fields base (word ++ bits fields base) spare left right⟩ := by
  induction fields generalizing word spare left with
  | nil =>
      obtain ⟨k, hk, ht⟩ := single_run base word spare left right n (by simp only [measure] at h; omega)
      refine ⟨k, by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega, ?_⟩
      simpa only [bits_length, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using ht
  | cons count fields ih =>
      let nextWord := word ++ CNFEncoding.literal ⟨count,true⟩
      obtain ⟨a, ha, ht⟩ := ih nextWord spare (innerFrame count left) (by
        simp only [measure, nextWord, List.length_append, CNFEncoding.literal_length, List.sum_cons, List.length_cons] at *
        omega)
      obtain ⟨b, hb, hu⟩ := seq_bounded_runs (machine fields.length) outward _ _ _ a (count+2) .accept ht
        (FramedSourceLoop.outward_run count (data fields base (nextWord ++ bits fields base) spare right) left)
      obtain ⟨c, hc, hv⟩ := LiteralFieldSource.run fields true count base word ((bits fields base).length+spare) left right
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs (LiteralFieldSource.machine fields.length true)
        (seq (machine fields.length) outward) _ _ _ c b .accept hv hu
      refine ⟨k, ?_, ?_⟩
      · have hp := LiteralFieldSource.runtime_le fields count base word.length n (by
          simp only [measure, List.sum_cons, List.length_cons] at h; omega)
        have hm : LiteralFieldSource.polynomial.eval n ≤ bodyPolynomial.eval n := by
          simp [LiteralFieldSource.polynomial, bodyPolynomial, Polynomial.eval, Nat.mul_add]
          omega
        have hcount : count ≤ n := by simp only [measure, List.sum_cons, List.length_cons] at h; omega
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at ha ⊢
        omega
      · simpa only [bits, List.length_append, CNFEncoding.literal_length, nextWord, List.append_assoc,
          Nat.add_assoc] using hr

theorem run (fields : List Nat) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime fields base word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape fields base word ((bits fields base).length+spare) left right⟩ k =
        ⟨.halted .accept, tape fields base (word ++ bits fields base) spare left right⟩ :=
  run_bounded fields base word spare left right _ (Nat.le_refl _)

theorem run_blank_tail (fields : List Nat) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime fields base word.length ∧ ∃ actual,
      steps (machine fields.length) ⟨.running (machine fields.length).start, tape fields base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (tape fields base (word ++ bits fields base) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run fields base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine fields.length)
    (tape_blank_tail fields base word ((bits fields base).length+0) left).symm ht
  exact ⟨k, hk, actual, ha, he⟩

end PNP.Intuitionistic.SATArithmetic.PositiveTermSource
