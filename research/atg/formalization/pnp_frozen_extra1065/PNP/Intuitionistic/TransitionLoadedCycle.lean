import PNP.Intuitionistic.TransitionIndexSetup

/-! A reusable invocation loads all three temporary indices from persistent
state, selects and generates one action, then erases the temporary workspace.
The persistent action value is unchanged; advancing it belongs to the loop. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionLoadedCycle

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open PreservingRowLookup (Row)

def rawMaster (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (after : BitString) :=
  TransitionRowNavigation.master states start (TransitionTableSelection.allRows leading row trailing)++after

def physicalGap (r : Registers) (gap : Nat) :=
  TransitionMetadata.space (TransitionMetadata.residue (TransitionDecodedCycle.code r))+gap+1

def inputTape (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  TransitionIndexSetup.inputTape r (rawMaster states start leading row trailing after) word (physicalGap r gap) capacity action right

def machine : TM 10526 := seq TransitionIndexSetup.machine TransitionTableCycle.cleanMachine

theorem cursor_eq (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hq : r.oldState = leading.length) (hs : r.readSymbol = PreservingRowLookup.symbolIndex s) :
    TransitionIndexSetup.outputTape r (rawMaster states start leading row trailing after) word (physicalGap r gap) capacity action right =
      TransitionTableCycle.inputTape r states start leading row trailing s action after word gap capacity
        (TransitionIndexSetup.persistent action right) := by
  simp only [TransitionIndexSetup.outputTape,TransitionIndexSetup.source,TransitionIndexSetup.span,
    TransitionTableCycle.inputTape,TransitionTableSelection.inputTape,TransitionRowNavigation.inputTape,
    TransitionSelectedCycle.rest,rawMaster,physicalGap,hq,hs,List.map_append,List.append_assoc]

theorem return_eq (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol) (hw : r.writeSymbol < 4) :
    TransitionTableCycle.cleanOutputTape r states start leading row trailing after word (gap+TransitionReusableCycle.freed r+1)
      capacity (TransitionIndexSetup.persistent action right) =
      inputTape r states start leading row trailing action after word (gap+r.nextState) capacity right := by
  rw [TransitionReusableCycle.gap_conservation r gap hw]
  simp only [TransitionTableCycle.cleanOutputTape,inputTape,TransitionIndexSetup.inputTape,TransitionIndexSetup.source,
    TransitionIndexSetup.span,rawMaster,physicalGap,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def runtime (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) :=
  TransitionIndexSetup.runtime r (rawMaster states start leading row trailing after) word (physicalGap r gap) capacity first.length+
    TransitionTableCycle.cleanRuntime r states start leading row trailing s first last after gap word.length

theorem run_capacity (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hq : r.oldState = leading.length) (hs : r.readSymbol = PreservingRowLookup.symbolIndex s)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last)
    (hw : r.writeSymbol < 4) (hcapacity : TransitionDecodedCycle.space r+1 ≤ capacity) :
    ∃ k, k ≤ runtime r states start leading row trailing s first last after word gap capacity ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape r states start leading row trailing first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      Tape.TapeEquiv actual (inputTape r states start leading row trailing first.length after (word++TransitionRegisterCycle.bits r)
        (gap+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length) right) := by
  obtain ⟨a,ha,middle,ht,hphysical⟩ := TransitionIndexSetup.run r (rawMaster states start leading row trailing after) word
    (physicalGap r gap) capacity first.length right
  rw [cursor_eq r states start leading row trailing s first.length after word gap capacity right hq hs] at hphysical
  obtain ⟨b,hb,output,hu,heq⟩ := TransitionTableCycle.clean_run_capacity r states start leading row trailing s first last after word gap capacity
    (TransitionIndexSetup.persistent first.length right) he hw hcapacity
  obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv TransitionTableCycle.cleanMachine hphysical hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionIndexSetup.machine TransitionTableCycle.cleanMachine _ _ _ a b .accept ht hactual
  rw [return_eq r states start leading row trailing first.length after (word++TransitionRegisterCycle.bits r)
    gap (capacity-(TransitionRegisterCycle.bits r).length) right hw] at heq
  exact ⟨k,by simp only [runtime]; omega,actual,hr,hactualEq.trans heq⟩

def polynomial : Polynomial := Polynomial.add TransitionIndexSetup.polynomial TransitionTableCycle.cleanPolynomial

theorem bounds (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity n : Nat)
    (he : TransitionTableSelection.chosen row s = TransitionSelectedCycle.values r first last)
    (hn : (fields r).sum+(TransitionTableCycle.master states start leading row trailing s after).length+
      gap+word.length+capacity+first.length+20 ≤ n) :
    runtime r states start leading row trailing s first last after word gap capacity ≤ polynomial.eval n ∧
      TransitionDecodedCycle.space r ≤ TransitionDecodedCycle.spacePolynomial.eval n := by
  obtain ⟨hc,hspace⟩ := TransitionTableCycle.clean_bounds r states start leading row trailing s first last after gap word.length n he (by omega)
  have hctx : (TransitionDecodedCycle.context r).sum ≤ (fields r).sum := by
    rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]; omega
  have hmaster : (rawMaster states start leading row trailing after).length ≤
      (TransitionTableCycle.master states start leading row trailing s after).length := by
    simp only [rawMaster,TransitionTableCycle.master,TransitionTableSelection.master,List.length_append]; omega
  have hgap := TransitionMetadata.space_le (TransitionMetadata.residue (TransitionDecodedCycle.code r))
  have hsetup := TransitionIndexSetup.runtime_le r (rawMaster states start leading row trailing after) word (physicalGap r gap)
    capacity first.length n (by dsimp only [physicalGap]; omega)
  exact ⟨by simp only [runtime,polynomial,Polynomial.eval_add]; omega,hspace⟩

end PNP.Intuitionistic.SATArithmetic.TransitionLoadedCycle
