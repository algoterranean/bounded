import PNP.Intuitionistic.TransitionTermSource
import PNP.TM.TransitionFits
import PNP.TM.WhenAccept

/-! Filter one encoded transition by its window boundary, then emit its
prepared six-literal term exactly when it fits. Both paths halt accepting and
preserve every numeric field; the false path emits nothing. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionChoiceSource

set_option maxRecDepth 10000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.Problems
open UnaryFieldOutput

def branch : TM 319 := through TransitionTermSource.machine 3
def machine : TM 334 := WhenAccept.machine TransitionFits.machine branch
def inputTape (code leftRoom rightRoom a b c d e f : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  tape [code,leftRoom,rightRoom,a,b,c,d,e] f word capacity left right
def bits (code leftRoom rightRoom a b c d e f : Nat) : BitString :=
  if TransitionFits.allowed code leftRoom rightRoom then TransitionTermSource.bits a b c d e f else []
def runtime (code leftRoom rightRoom a b c d e f written : Nat) : Nat :=
  TransitionTermSource.runtime a b c d e f written+4*code+4*leftRoom+2*rightRoom+19

theorem branch_run (code leftRoom rightRoom a b c d e f : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ TransitionTermSource.runtime a b c d e f word.length+2*code+2*leftRoom+2*rightRoom+12 ∧
      steps branch ⟨.running branch.start,
        inputTape code leftRoom rightRoom a b c d e f word ((TransitionTermSource.bits a b c d e f).length+spare) left right⟩ k =
        ⟨.halted .accept, inputTape code leftRoom rightRoom a b c d e f (word ++ TransitionTermSource.bits a b c d e f) spare left right⟩ := by
  obtain ⟨a', ha, ht⟩ := TransitionTermSource.run a b c d e f word spare (frame [code,leftRoom,rightRoom] left) right
  obtain ⟨k, hk, hr⟩ := through_fields_run TransitionTermSource.machine [code,leftRoom,rightRoom] [a,b,c,d,e] f word
    (word ++ TransitionTermSource.bits a b c d e f) ((TransitionTermSource.bits a b c d e f).length+spare) spare left right a' ht
  exact ⟨k, by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hk; omega, hr⟩

theorem run (code leftRoom rightRoom a b c d e f : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime code leftRoom rightRoom a b c d e f word.length ∧
      steps machine ⟨.running machine.start,
        inputTape code leftRoom rightRoom a b c d e f word ((bits code leftRoom rightRoom a b c d e f).length+spare) left right⟩ k =
        ⟨.halted .accept, inputTape code leftRoom rightRoom a b c d e f
          (word ++ bits code leftRoom rightRoom a b c d e f) spare left right⟩ := by
  cases hfit : TransitionFits.allowed code leftRoom rightRoom with
  | false =>
      obtain ⟨a', ha, ht⟩ := TransitionFits.run code leftRoom rightRoom (data [a,b,c,d,e] f word spare right) left
      have ht' : steps TransitionFits.machine ⟨.running TransitionFits.machine.start,
          inputTape code leftRoom rightRoom a b c d e f word spare left right⟩ a' =
          ⟨.halted .reject,inputTape code leftRoom rightRoom a b c d e f word spare left right⟩ := by
        simpa only [hfit, TransitionFits.outcome] using ht
      obtain ⟨k, hk, hr⟩ := WhenAccept.skip TransitionFits.machine branch _ _ a' ht'
      refine ⟨k, by simp only [TransitionFits.runtime] at ha; simp only [runtime]; omega, ?_⟩
      simpa only [bits, hfit, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add, List.append_nil] using hr
  | true =>
      obtain ⟨a', ha, ht⟩ := TransitionFits.run code leftRoom rightRoom
        (data [a,b,c,d,e] f word ((TransitionTermSource.bits a b c d e f).length+spare) right) left
      have ht' : steps TransitionFits.machine ⟨.running TransitionFits.machine.start,
          inputTape code leftRoom rightRoom a b c d e f word ((TransitionTermSource.bits a b c d e f).length+spare) left right⟩ a' =
          ⟨.halted .accept,inputTape code leftRoom rightRoom a b c d e f word ((TransitionTermSource.bits a b c d e f).length+spare) left right⟩ := by
        simpa only [hfit, TransitionFits.outcome] using ht
      obtain ⟨b', hb, hu⟩ := branch_run code leftRoom rightRoom a b c d e f word spare left right
      obtain ⟨k, hk, hr⟩ := WhenAccept.take TransitionFits.machine branch _ _ _ a' b' .accept ht' hu
      refine ⟨k, by simp only [TransitionFits.runtime] at ha; simp only [runtime]; omega, ?_⟩
      simpa only [bits, hfit, ↓reduceIte] using hr

def polynomial : Polynomial := Polynomial.add TransitionTermSource.polynomial [19,4]

theorem runtime_le (code leftRoom rightRoom a b c d e f written n : Nat)
    (h : code+leftRoom+rightRoom+a+b+c+d+e+f+written ≤ n) :
    runtime code leftRoom rightRoom a b c d e f written ≤ polynomial.eval n := by
  have ht := TransitionTermSource.runtime_le a b c d e f written n (by omega)
  simp only [runtime, polynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem bits_length_le (code leftRoom rightRoom a b c d e f : Nat) :
    (bits code leftRoom rightRoom a b c d e f).length ≤ a+b+c+d+e+f+20 := by
  unfold bits
  split
  · exact Nat.le_of_eq (TransitionTermSource.bits_length _ _ _ _ _ _)
  · exact Nat.zero_le _

theorem run_blank_tail (code leftRoom rightRoom a b c d e f : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime code leftRoom rightRoom a b c d e f word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape code leftRoom rightRoom a b c d e f word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (inputTape code leftRoom rightRoom a b c d e f (word ++ bits code leftRoom rightRoom a b c d e f) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run code leftRoom rightRoom a b c d e f word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (tape_blank_tail [code,leftRoom,rightRoom,a,b,c,d,e] f word ((bits code leftRoom rightRoom a b c d e f).length+0) left).symm ht
  exact ⟨k,hk,actual,ha,he⟩

theorem selected_term (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    bits (Encoding.encodeTransition tr) head (width-(head+1))
      (old+Encoding.encodeMachineState q) (TableauRow.headBase old n+head)
      (TableauRow.cellBase old n width head+Encoding.encodeSymbol s)
      (next+Encoding.encodeMachineState tr.nextState) (TableauRow.headBase next n+FiniteWindow.nextPosition head tr.move)
      (TableauRow.cellBase next n width head+Encoding.encodeSymbol tr.write) =
        if TableauStep.fits width head tr.move then TransitionTermSource.termBits old next width q head s tr else [] := by
  rw [bits, TransitionFits.allowed_encoded]
  rfl

theorem source_cons (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (rest : LocalConstraints.Constraint) :
    bits (Encoding.encodeTransition tr) head (width-(head+1))
      (old+Encoding.encodeMachineState q) (TableauRow.headBase old n+head)
      (TableauRow.cellBase old n width head+Encoding.encodeSymbol s)
      (next+Encoding.encodeMachineState tr.nextState) (TableauRow.headBase next n+FiniteWindow.nextPosition head tr.move)
      (TableauRow.cellBase next n width head+Encoding.encodeSymbol tr.write) ++ CNFEncoding.clauses rest =
        CNFEncoding.clauses ((([tr].filter (fun t => TableauStep.fits width head t.move)).map
          (TableauStep.term old next width q head s)) ++ rest) := by
  rw [selected_term]
  cases hf : TableauStep.fits width head tr.move <;>
    simp [hf, TransitionTermSource.source_cons]

end PNP.Intuitionistic.SATArithmetic.TransitionChoiceSource
