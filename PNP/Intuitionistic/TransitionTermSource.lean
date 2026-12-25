import PNP.Intuitionistic.PositiveTermSource
import PNP.Complexity.TableauStep

/-! The fixed six-literal transition-alternative writer. This subroutine
expects its six indices already present as unary fields; it emits the exact
term source and preserves all indices and both exterior frames. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionTermSource

set_option maxRecDepth 10000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems
open UnaryFieldOutput

def machine : TM 307 := PositiveTermSource.machine 5
def bits (a b c d e f : Nat) : BitString := PositiveTermSource.bits [a,b,c,d,e] f
def runtime (a b c d e f written : Nat) : Nat := PositiveTermSource.runtime [a,b,c,d,e] f written

theorem bits_length (a b c d e f : Nat) : (bits a b c d e f).length = a+b+c+d+e+f+20 := by
  simp only [bits, PositiveTermSource.bits_length, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem run (a b c d e f : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime a b c d e f word.length ∧
      steps machine ⟨.running machine.start, tape [a,b,c,d,e] f word ((bits a b c d e f).length+spare) left right⟩ k =
        ⟨.halted .accept, tape [a,b,c,d,e] f (word ++ bits a b c d e f) spare left right⟩ :=
  PositiveTermSource.run [a,b,c,d,e] f word spare left right

theorem run_blank_tail (a b c d e f : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime a b c d e f word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, tape [a,b,c,d,e] f word 0 left []⟩ k = ⟨.halted .accept, actual⟩ ∧
        TapeEquiv actual (tape [a,b,c,d,e] f (word ++ bits a b c d e f) 0 left []) :=
  PositiveTermSource.run_blank_tail [a,b,c,d,e] f word left

def dimensionPolynomial : Polynomial := [25,2]
def polynomial : Polynomial := Polynomial.scalarMul 6
  (Polynomial.add (Polynomial.compose PositiveTermSource.bodyPolynomial dimensionPolynomial) [27,2])

theorem polynomial_eval (n : Nat) : polynomial.eval n =
    6*(PositiveTermSource.bodyPolynomial.eval (dimensionPolynomial.eval n)+dimensionPolynomial.eval n+2) := by
  simp only [polynomial, Polynomial.eval_scalarMul, Polynomial.eval_add, Polynomial.eval_compose, dimensionPolynomial,
    Polynomial.eval]
  congr 1
  omega

theorem runtime_le (a b c d e f written n : Nat) (h : a+b+c+d+e+f+written ≤ n) :
    runtime a b c d e f written ≤ polynomial.eval n := by
  have hm : PositiveTermSource.measure [a,b,c,d,e] f written ≤ dimensionPolynomial.eval n := by
    simp only [PositiveTermSource.measure, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      dimensionPolynomial, Polynomial.eval]
    omega
  have hp := Polynomial.eval_mono PositiveTermSource.bodyPolynomial hm
  rw [polynomial_eval]
  apply Nat.mul_le_mul_left 6
  omega

def termFields (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) : List Nat :=
  [old+Encoding.encodeMachineState q,
   TableauRow.headBase old n+head,
   TableauRow.cellBase old n width head+Encoding.encodeSymbol s,
   next+Encoding.encodeMachineState tr.nextState,
   TableauRow.headBase next n+FiniteWindow.nextPosition head tr.move]

def lastIndex (next n width head : Nat) (tr : Transition n) : Nat :=
  TableauRow.cellBase next n width head+Encoding.encodeSymbol tr.write

def termBits (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) : BitString :=
  PositiveTermSource.bits (termFields old next width q head s tr) (lastIndex next n width head tr)

theorem term_source (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    termBits old next width q head s tr = CNFEncoding.literals (TableauStep.term old next width q head s tr) ++ [false,false] := by
  simpa only [termBits, termFields, lastIndex, TableauStep.term, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil] using PositiveTermSource.source_eq (termFields old next width q head s tr) (lastIndex next n width head tr)

theorem source_cons (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (rest : LocalConstraints.Constraint) :
    termBits old next width q head s tr ++ CNFEncoding.clauses rest =
      CNFEncoding.clauses (TableauStep.term old next width q head s tr :: rest) := by
  rw [term_source]
  rfl

theorem term_run (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ PositiveTermSource.runtime (termFields old next width q head s tr) (lastIndex next n width head tr) word.length ∧
      steps machine ⟨.running machine.start,
        tape (termFields old next width q head s tr) (lastIndex next n width head tr) word
          ((termBits old next width q head s tr).length+spare) left right⟩ k =
        ⟨.halted .accept, tape (termFields old next width q head s tr) (lastIndex next n width head tr)
          (word ++ termBits old next width q head s tr) spare left right⟩ :=
  PositiveTermSource.run (termFields old next width q head s tr) (lastIndex next n width head tr) word spare left right

theorem termIndices_le (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (written limit : Nat) (hi : head < width) (hf : TableauStep.fits width head tr.move = true)
    (h : old+next+n+width+written ≤ limit) :
    (termFields old next width q head s tr).sum+lastIndex next n width head tr+written ≤ 12*limit+16 := by
  have hq := TableauRow.state_lt q
  have ht := TableauRow.state_lt tr.nextState
  have hs := Encoding.encodeSymbol_lt s
  have hw := Encoding.encodeSymbol_lt tr.write
  have hh := TableauStep.next_lt hi hf
  simp only [termFields, lastIndex, List.sum_cons, List.sum_nil, TableauRow.headBase, TableauRow.cellBase]
  omega

theorem termSize_le (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (limit : Nat) (hi : head < width) (hf : TableauStep.fits width head tr.move = true)
    (h : old+next+n+width ≤ limit) : (termBits old next width q head s tr).length ≤ 12*limit+36 := by
  have hx := termIndices_le old next width q head s tr 0 limit hi hf (by omega)
  rw [termBits, PositiveTermSource.bits_length]
  have hl : (termFields old next width q head s tr).length = 5 := rfl
  rw [hl]
  omega

def tableauPolynomial : Polynomial := Polynomial.compose polynomial [16,12]

theorem termRuntime_le (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (written limit : Nat) (hi : head < width) (hf : TableauStep.fits width head tr.move = true)
    (h : old+next+n+width+written ≤ limit) :
    PositiveTermSource.runtime (termFields old next width q head s tr) (lastIndex next n width head tr) written ≤
      tableauPolynomial.eval limit := by
  have hx := termIndices_le old next width q head s tr written limit hi hf h
  rw [tableauPolynomial, Polynomial.eval_compose]
  apply runtime_le
  simp only [termFields, List.sum_cons, List.sum_nil] at hx
  simp only [Polynomial.eval]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionTermSource
