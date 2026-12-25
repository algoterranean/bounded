import PNP.TM.TransitionMetadataLoad
import PNP.Intuitionistic.TransitionRegisterCycle

/-! A selected unary transition code in the preserved binary master now feeds
the actual transition-source generator. The seven context fields, marked master
layout and two blank regions are still supplied by a future traversal frontend.
This contract does not validate an arbitrary machine description. -/

namespace PNP.Intuitionistic.SATArithmetic.TransitionDecodedCycle

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems TransitionPositionSource

def context (r : Registers) : List Nat :=
  [r.old,r.next,r.states,r.width,r.head,r.oldState,r.readSymbol]
def code (r : Registers) : Nat := 12*r.nextState+3*r.writeSymbol+r.direction.val
def master (r : Registers) (before after : BitString) := TransitionMetadata.master before (code r) after
def leftFrame (r : Registers) (before after : BitString) (gap : Nat) :=
  MarkedFieldOutput.frame (TransitionMetadataLoad.bridge r.nextState r.writeSymbol r.direction.val
    (master r before after) (gap+1)) []
def space (r : Registers) := r.nextState+r.writeSymbol+r.direction.val+3+TransitionRegisterCycle.space r
def runtime (r : Registers) (before after : BitString) (gap written : Nat) :=
  TransitionMetadata.runtime before.length r.nextState (master r before after).length (TransitionMetadata.residue (code r)) +
  TransitionMetadataLoad.runtime r.nextState r.writeSymbol r.direction.val (master r before after) (gap+1) (context r) written +
  TransitionRegisterCycle.runtime r written

def machine : TM 9786 := seq TransitionMetadataLoad.decode TransitionRegisterCycle.machine

theorem metadata (r : Registers) (hw : r.writeSymbol < 4) :
    code r/12 = r.nextState ∧ (code r%12)/3 = r.writeSymbol ∧ (code r%12)%3 = r.direction.val := by
  have hd := r.direction.isLt
  dsimp [code]
  omega

theorem context_fields (r : Registers) : context r ++ [r.nextState,r.writeSymbol,r.direction.val] = fields r := rfl

def inputTape (r : Registers) (before after word : BitString) (gap capacity : Nat) (right : List Symbol) : Tape :=
  TransitionMetadata.inputTape before (code r) after (TransitionMetadata.space (TransitionMetadata.residue (code r))+gap+1)
    (.mark :: UnaryFieldOutput.data (context r) 0 word capacity right)

theorem run (r : Registers) (before after word : BitString) (gap spare : Nat) (right : List Symbol)
    (hw : r.writeSymbol < 4) :
    ∃ k, k ≤ runtime r before after gap word.length ∧
      steps machine ⟨.running machine.start,inputTape r before after word gap (space r+spare+1) right⟩ k =
        ⟨.halted .accept, UnaryFieldOutput.tape (fields r) 0 (word ++ TransitionRegisterCycle.bits r)
          (TransitionRegisterCycle.space r+spare+1-(TransitionRegisterCycle.bits r).length)
          (leftFrame r before after gap) right⟩ := by
  obtain ⟨hq, hs, hd⟩ := metadata r hw
  obtain ⟨a, ha, ht⟩ := TransitionMetadataLoad.decode_run before after (code r) gap (context r) word
    (TransitionRegisterCycle.space r+spare) right rfl
  rw [hq, hs, hd, context_fields] at ht
  rw [hq, hs, hd] at ha
  have hcap : r.nextState+r.writeSymbol+r.direction.val+(TransitionRegisterCycle.space r+spare)+4 =
      space r+spare+1 := by dsimp [space]; omega
  rw [hcap] at ht
  obtain ⟨b, hb, hu⟩ := TransitionRegisterCycle.run r word spare (leftFrame r before after gap) right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs TransitionMetadataLoad.decode TransitionRegisterCycle.machine
    _ _ _ a b .accept ht hu
  exact ⟨k, by simp only [runtime, master]; omega, hr⟩

def polynomial : Polynomial := Polynomial.add TransitionMetadata.polynomial
  (Polynomial.add TransitionMetadataLoad.polynomial TransitionRegisterCycle.polynomial)
def spacePolynomial : Polynomial := [313,249]

theorem bounds (r : Registers) (before after : BitString) (gap written n : Nat)
    (h : (fields r).sum+10+(master r before after).length+gap+written ≤ n) :
    runtime r before after gap written ≤ polynomial.eval n ∧ space r ≤ spacePolynomial.eval n := by
  have hfields : (fields r).sum = (context r).sum+r.nextState+r.writeSymbol+r.direction.val := by
    rw [← context_fields]
    simp only [List.sum_append_nat, List.sum_cons, List.sum_nil]
    omega
  have hbefore : before.length ≤ (master r before after).length :=
    (TransitionMetadata.master_bounds before after (code r)).1
  have hmeta := TransitionMetadata.runtime_le before.length r.nextState (master r before after).length n
    (TransitionMetadata.residue (code r)) (by omega) (by omega) (by omega)
  have hload := TransitionMetadataLoad.runtime_le r.nextState r.writeSymbol r.direction.val
    (master r before after) (gap+1) (context r) written n (by
      have hc : (context r).length = 7 := rfl
      rw [hc]; omega)
  obtain ⟨hcycle, hspace⟩ := TransitionRegisterCycle.bounds r written n (by omega)
  constructor
  · simp only [runtime, polynomial, Polynomial.eval_add]
    omega
  · simp only [space, spacePolynomial, TransitionRegisterCycle.spacePolynomial, Polynomial.eval,
      Nat.mul_zero, Nat.add_zero] at *
    omega

theorem code_transition (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    code (ofTransition old next width q head s tr) = Encoding.encodeTransition tr := by
  simp only [code, ofTransition, Encoding.encodeTransition, Nat.mul_comm]

theorem source_cons (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n)
    (rest : LocalConstraints.Constraint) :
    TransitionRegisterCycle.bits (ofTransition old next width q head s tr) ++ CNFEncoding.clauses rest =
      CNFEncoding.clauses ((([tr].filter (fun t => TableauStep.fits width head t.move)).map
        (TableauStep.term old next width q head s)) ++ rest) :=
  TransitionRegisterCycle.source_cons old next width q head s tr rest

end PNP.Intuitionistic.SATArithmetic.TransitionDecodedCycle
