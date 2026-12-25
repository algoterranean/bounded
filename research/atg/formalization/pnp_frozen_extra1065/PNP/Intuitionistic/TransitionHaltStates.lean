import PNP.Intuitionistic.TransitionHaltRow
import PNP.Intuitionistic.TransitionStateReset

/-! Append both synthetic halt rows in order, then restore the state counter
to zero for the next head position. The input oldState is the accepting-halt
code n when composing this machine after the running-state loop. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHaltStates

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open TransitionStateAdvance (setState)
open TransitionSymbolRegister (setSymbol)

def first (r : Registers) := TransitionHaltRow.bits r
def second (r : Registers) := TransitionHaltRow.bits (setState r)
def bits (r : Registers) := first r++second r
def required (r : Registers) := TransitionHaltRow.required r+TransitionHaltRow.required (setState r)+2
def tail : TM 33940 := seq TransitionHaltRow.machine TransitionStateReset.machine
def rest : TM 33998 := seq TransitionStateAdvance.machine tail
def machine : TM 67843 := seq TransitionHaltRow.machine rest
def measure (r : Registers) (master word : BitString) (gap capacity : Nat) :=
  (TransitionDecodedCycle.context r).sum+master.length+gap+word.length+capacity+20
def polynomial : Polynomial := Polynomial.add TransitionHaltRow.polynomial
  (Polynomial.add TransitionStateAdvance.polynomial
    (Polynomial.add TransitionHaltRow.polynomial TransitionStateReset.polynomial))

theorem context_advance (r : Registers) :
    (TransitionDecodedCycle.context (setState r)).sum=(TransitionDecodedCycle.context r).sum+1 := by
  simp only [TransitionDecodedCycle.context,setState,List.sum_cons,List.sum_nil]; omega
theorem symbol_zero (r : Registers) (hs : r.readSymbol=0) : setSymbol r 0=r := by
  cases r
  simp only [setSymbol] at *
  subst hs
  rfl
theorem first_le (r : Registers) : (first r).length≤TransitionHaltRow.required r := by
  have h := TransitionHaltRow.emitted_le r 4
  simp only [first,TransitionHaltRow.bits,TransitionHaltRow.required]; omega
theorem second_le (r : Registers) : (second r).length≤TransitionHaltRow.required (setState r) := first_le (setState r)

theorem run (r : Registers) (master word : BitString) (gap capacity action limit : Nat) (right : List Symbol)
    (hs : r.readSymbol=0) (hc : required r≤capacity) (hn : measure r master word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (TransitionStateReset.result r) master (word++bits r) gap
            (capacity-(bits r).length+r.oldState) action right) := by
  have hf := first_le r
  have hsnd := second_le r
  have hctx := context_advance r
  have h0 : TransitionHaltRow.required r≤capacity := by simp only [required] at hc; omega
  have h1 : 1≤capacity-(first r).length := by simp only [required] at hc; omega
  have h2 : TransitionHaltRow.required (setState r)≤capacity-(first r).length-1 := by simp only [required] at hc; omega
  have h3 : 1≤capacity-(first r).length-1-(second r).length := by simp only [required] at hc; omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TransitionHaltRow.run r master word gap capacity action limit right h0 (by
    simp only [TransitionHaltRow.measure,measure] at *; omega)
  rw [symbol_zero r hs] at ht heq
  obtain ⟨b,hb,hu⟩ := TransitionStateAdvance.run r master (word++first r) gap (capacity-(first r).length) action right h1
  have hb' := TransitionStateAdvance.runtime_le r master (word++first r) gap limit (by
    simp only [List.length_append]
    simp only [measure] at hn; omega)
  obtain ⟨c,hcc,middle2,hv,heq2⟩ := TransitionHaltRow.run (setState r) master (word++first r) gap
    (capacity-(first r).length-1) action limit right h2 (by
      simp only [TransitionHaltRow.measure,context_advance,List.length_append]
      simp only [measure] at hn; omega)
  rw [symbol_zero (setState r) hs] at hv heq2
  obtain ⟨d,hd,hw⟩ := TransitionStateReset.run (setState r) master ((word++first r)++second r) gap
    (capacity-(first r).length-1-(second r).length) action right hs h3
  have hd' := TransitionStateReset.runtime_le (setState r) master ((word++first r)++second r) gap limit (by
    simp only [context_advance,List.length_append]
    simp only [measure] at hn; omega)
  obtain ⟨output,hreset,hout⟩ := run_of_tapeEquiv TransitionStateReset.machine heq2 hw
  obtain ⟨cd,hcd,hrowReset⟩ := seq_bounded_runs TransitionHaltRow.machine TransitionStateReset.machine _ _ _ c d .accept hv hreset
  obtain ⟨bcd,hbcd,hrest⟩ := seq_bounded_runs TransitionStateAdvance.machine tail _ _ _ b cd .accept hu hrowReset
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv rest heq hrest
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionHaltRow.machine rest _ _ _ a bcd .accept ht hactual
  refine ⟨k,?_,actual,hr,?_⟩
  · rw [polynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add]; omega
  · have he : capacity-(first r).length-1-(second r).length+(r.oldState+1)=capacity-(bits r).length+r.oldState := by
      simp only [bits,List.length_append]; omega
    have hout' := hphysical.trans hout
    change Tape.TapeEquiv actual (TransitionIndexSetup.inputTape (TransitionStateReset.result r) master
      ((word++first r)++second r) gap (capacity-(first r).length-1-(second r).length+(r.oldState+1)) action right) at hout'
    rw [he] at hout'
    simpa only [bits,List.append_assoc] using hout'

theorem source (n old next width head : Nat) :
    bits (ofTransition old next width (.halted .accept : MachineState n) head .zero ⟨.halted .accept,.zero,.stay⟩)=
      CNFEncoding.clauses (([HaltState.accept,HaltState.reject]).flatMap fun h =>
        TableauStep.symbols.map fun s => TableauStep.term old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩) := by
  have ha := TransitionHaltRow.source n old next width .accept head
  have hr := TransitionHaltRow.source n old next width .reject head
  have hb : second (ofTransition old next width (.halted .accept : MachineState n) head .zero ⟨.halted .accept,.zero,.stay⟩)=
      TransitionHaltRow.bits (ofTransition old next width (.halted .reject : MachineState n) head .zero ⟨.halted .reject,.zero,.stay⟩) := rfl
  simp only [bits,first,hb,ha,hr,List.flatMap_cons,List.flatMap_nil,List.append_nil,CNFEncoding.clauses_append]

def sourceSize (r : Registers) := (TransitionDecodedCycle.context r).sum+20
def workspacePolynomial : Polynomial := [2540,3976]

theorem required_bound (r : Registers) (limit : Nat) (hn : sourceSize r≤limit) :
    required r≤workspacePolynomial.eval limit := by
  have ha := TransitionHaltRow.required_bound r limit (by
    simp only [TransitionHaltRow.sourceSize,sourceSize] at *; omega)
  have hb := TransitionHaltRow.required_bound (setState r) limit (by
    simp only [TransitionHaltRow.sourceSize,context_advance]
    simp only [sourceSize] at hn; omega)
  simp only [TransitionHaltRow.workspacePolynomial,Polynomial.eval] at ha hb
  simp only [required,workspacePolynomial,Polynomial.eval]; omega

end PNP.Intuitionistic.SATArithmetic.TransitionHaltStates
