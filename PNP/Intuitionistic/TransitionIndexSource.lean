import PNP.TM.UnaryRegisterProgram
import PNP.Intuitionistic.TransitionChoiceSource

/-! Compute the six transition-literal indices from a fixed bank of source
counters. Every addition scans unary tape fields using the compiled register
program. The source bank is preserved for later transition enumeration. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionIndexSource

set_option maxRecDepth 10000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems
open UnaryFieldOutput UnaryRegisterProgram

structure Registers where
  old : Nat
  next : Nat
  states : Nat
  width : Nat
  head : Nat
  oldState : Nat
  nextState : Nat
  readSymbol : Nat
  writeSymbol : Nat
  nextHead : Nat
  code : Nat
  leftRoom : Nat
  rightRoom : Nat

def sources (r : Registers) : List Nat :=
  [r.old,r.next,r.states,r.width,r.head,r.oldState,r.nextState,r.readSymbol,
    r.writeSymbol,r.nextHead,r.code,r.leftRoom,r.rightRoom]

def indices (r : Registers) : List Nat :=
  [r.old+r.oldState, r.old+r.states+2+r.head,
    r.old+r.states+2+r.width+4*r.head+r.readSymbol,
    r.next+r.nextState, r.next+r.states+2+r.nextHead]

def lastIndex (r : Registers) : Nat := r.next+r.states+2+r.width+4*r.head+r.writeSymbol

def program : Program 13 :=
  .add ⟨0,by decide⟩ <| .add ⟨5,by decide⟩ <| .save <|
  .add ⟨0,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .add ⟨4,by decide⟩ <| .save <|
  .add ⟨0,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .add ⟨3,by decide⟩ <|
    .add ⟨4,by decide⟩ <| .add ⟨4,by decide⟩ <| .add ⟨4,by decide⟩ <| .add ⟨4,by decide⟩ <| .add ⟨7,by decide⟩ <| .save <|
  .add ⟨1,by decide⟩ <| .add ⟨6,by decide⟩ <| .save <|
  .add ⟨1,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .add ⟨9,by decide⟩ <| .save <|
  .add ⟨1,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .add ⟨3,by decide⟩ <|
    .add ⟨4,by decide⟩ <| .add ⟨4,by decide⟩ <| .add ⟨4,by decide⟩ <| .add ⟨4,by decide⟩ <| .add ⟨8,by decide⟩ <| .done

def machine := UnaryRegisterProgram.machine program
def runtime (r : Registers) (written : Nat) := UnaryRegisterProgram.runtime program (sources r) 0 written
def space (r : Registers) := UnaryRegisterProgram.space program (sources r) 0
def polynomial := UnaryRegisterProgram.polynomial program
def spacePolynomial := UnaryRegisterProgram.spacePolynomial program

theorem eval_program (r : Registers) :
    eval program (sources r) 0 = (sources r ++ indices r,lastIndex r) := by
  simp only [program, eval, UnaryFieldArithmetic.lookup, sources, indices, lastIndex,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.cons_append, List.nil_append, Nat.zero_add, Nat.succ_mul, Nat.zero_mul, Nat.add_assoc]

theorem run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (sources r) 0 word (space r+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (sources r ++ indices r) (lastIndex r) word (spare+1) left right⟩ := by
  simpa only [eval_program] using UnaryRegisterProgram.run program (sources r) 0 word spare left right rfl

theorem bounds (r : Registers) (written n : Nat) (h : (sources r).sum+13+written ≤ n) :
    runtime r written ≤ polynomial.eval n ∧ space r ≤ spacePolynomial.eval n := by
  exact UnaryRegisterProgram.bounds program (sources r) 0 written n rfl (by simpa only [sources,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_zero] using h)

theorem space_eq (r : Registers) : space r = (indices r).sum+lastIndex r+5 := by
  have hh := eval_measure program (sources r) 0
  rw [eval_program] at hh
  change (sources r ++ indices r).sum+(sources r ++ indices r).length+lastIndex r =
    (sources r).sum+(sources r).length+0+space r at hh
  have hl : (sources r).length = 13 := rfl
  have hi : (indices r).length = 5 := rfl
  simp only [List.sum_append_nat, List.length_append, hl, hi] at hh
  omega

theorem indices_le (r : Registers) : (indices r).sum+lastIndex r ≤ 9*(sources r).sum+8 := by
  simp only [indices, lastIndex, sources, List.sum_cons, List.sum_nil]
  omega

theorem run_blank_tail (r : Registers) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (sources r) 0 word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (sources r ++ indices r) (lastIndex r) word 0 left []) := by
  simpa only [eval_program] using UnaryRegisterProgram.run_blank_tail program (sources r) 0 word left rfl

def ofTransition (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) : Registers :=
  ⟨old,next,n,width,head,Encoding.encodeMachineState q,Encoding.encodeMachineState tr.nextState,
    Encoding.encodeSymbol s,Encoding.encodeSymbol tr.write,FiniteWindow.nextPosition head tr.move,
    Encoding.encodeTransition tr,head,width-(head+1)⟩

theorem indices_transition (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    indices (ofTransition old next width q head s tr) = TransitionTermSource.termFields old next width q head s tr := by
  simp only [indices, ofTransition, TransitionTermSource.termFields, TableauRow.headBase, TableauRow.cellBase,
    Nat.add_assoc]

theorem lastIndex_transition (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    lastIndex (ofTransition old next width q head s tr) = TransitionTermSource.lastIndex next n width head tr := by
  simp only [lastIndex, ofTransition, TransitionTermSource.lastIndex, TableauRow.headBase, TableauRow.cellBase,
    Nat.add_assoc]

end PNP.Intuitionistic.SATArithmetic.TransitionIndexSource
