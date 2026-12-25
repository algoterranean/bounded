import PNP.Intuitionistic.TransitionHaltSource
import PNP.Intuitionistic.TransitionSymbolRegister
import PNP.TM.Repeat

/-! Four synthetic stay-put alternatives, with the read-symbol counter
restored to zero. The same finite control handles accepting and rejecting
halt states; their numeric codes remain in the retained context. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHaltRow

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open TransitionSymbolRegister (setSymbol)

def emitted (r : Registers) : Nat → BitString
  | 0 => []
  | i+1 => emitted r i++TransitionHaltSource.bits (setSymbol r i)
def reserved (r : Registers) : Nat → Nat
  | 0 => 0
  | i+1 => reserved r i+TransitionHaltSource.required (setSymbol r i)
def bits (r : Registers) := emitted r 4
def required (r : Registers) := reserved r 4+5

theorem reserved_mono (r : Registers) (i j : Nat) (hij : i≤j) : reserved r i≤reserved r j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i=j+1
    · subst i; exact Nat.le_refl _
    · have h := ih (by omega); simp only [reserved]; omega

theorem emitted_le (r : Registers) (i : Nat) : (emitted r i).length≤reserved r i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have h := TransitionHaltSource.bits_le_required (setSymbol r i)
    simp only [emitted,reserved,List.length_append]; omega

theorem context_le (r : Registers) (i : Nat) :
    (TransitionDecodedCycle.context (setSymbol r i)).sum≤(TransitionDecodedCycle.context r).sum+i := by
  simp only [TransitionDecodedCycle.context,setSymbol,List.sum_cons,List.sum_nil]; omega
theorem firstSix_le (r : Registers) :
    (TransitionSymbolRegister.firstSix r).sum≤(TransitionDecodedCycle.context r).sum := by
  simp only [TransitionSymbolRegister.firstSix,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]; omega

def stage : TM 8445 := seq TransitionHaltSource.machine TransitionSymbolRegister.advance
def repeated : TM 33781 := Repeat.machine stage 4
def machine : TM 33845 := seq repeated TransitionSymbolRegister.reset
def stagePolynomial : Polynomial := Polynomial.add TransitionHaltSource.polynomial TransitionSymbolRegister.advancePolynomial
def polynomial : Polynomial := Polynomial.add (Polynomial.scalarMul 4 stagePolynomial)
  (Polynomial.add TransitionSymbolRegister.resetPolynomial [1])
def measure (r : Registers) (master word : BitString) (gap capacity : Nat) :=
  (TransitionDecodedCycle.context r).sum+master.length+gap+word.length+capacity+16
def atStage (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) (i : Nat) :=
  TransitionIndexSetup.inputTape (setSymbol r i) master (word++emitted r i) gap
    (capacity-((emitted r i).length+i)) action right

theorem stage_run (r : Registers) (master word : BitString) (gap capacity action limit : Nat) (right : List Symbol)
    (i : Nat) (hi : i<4) (hc : required r≤capacity) (hn : measure r master word gap capacity≤limit) :
    ∃ k, k≤stagePolynomial.eval limit ∧
      steps stage ⟨.running stage.start,atStage r master word gap capacity action right i⟩ k=
        ⟨.halted .accept,atStage r master word gap capacity action right (i+1)⟩ := by
  have he := emitted_le r i
  have he' := emitted_le r (i+1)
  have hr := reserved_mono r (i+1) 4 (by omega)
  have hnext : reserved r (i+1)=reserved r i+TransitionHaltSource.required (setSymbol r i) := rfl
  have hcap : TransitionHaltSource.required (setSymbol r i)+1≤capacity-((emitted r i).length+i) := by
    simp only [required] at hc; omega
  obtain ⟨a,ha,ht⟩ := TransitionHaltSource.run (setSymbol r i) master (word++emitted r i) gap
    (capacity-((emitted r i).length+i)) action right (by omega)
  have hctx := context_le r i
  have hsize : (TransitionHaltSource.context (setSymbol r i)).sum+master.length+gap+(word++emitted r i).length+12≤limit := by
    simp only [measure] at hn
    simp only [List.length_append,TransitionHaltSource.context]; omega
  have hbound := (TransitionHaltSource.bounds (setSymbol r i) master gap (word++emitted r i).length limit hsize).1
  have hword : (word++emitted r i)++TransitionHaltSource.bits (setSymbol r i)=word++emitted r (i+1) := by
    rw [emitted,List.append_assoc]
  rw [hword] at ht
  have hbits := TransitionHaltSource.bits_le_required (setSymbol r i)
  obtain ⟨b,hb,hu⟩ := TransitionSymbolRegister.advance_run (setSymbol r i) master (word++emitted r (i+1)) gap
    (capacity-((emitted r i).length+i)-(TransitionHaltSource.bits (setSymbol r i)).length) action right (by omega)
  have hsix := firstSix_le r
  have hadvance := TransitionSymbolRegister.advanceRuntime_le (setSymbol r i) master (word++emitted r (i+1)) gap limit (by
    change master.length+gap+(TransitionSymbolRegister.firstSix r).sum+i+(word++emitted r (i+1)).length≤limit
    simp only [List.length_append]
    simp only [measure,required] at hn hc; omega)
  obtain ⟨k,hk,hrun⟩ := seq_bounded_runs TransitionHaltSource.machine TransitionSymbolRegister.advance _ _ _ a b .accept ht hu
  have hcapacity : capacity-((emitted r i).length+i)-(TransitionHaltSource.bits (setSymbol r i)).length-1=
      capacity-((emitted r (i+1)).length+(i+1)) := by
    simp only [emitted,List.length_append]; omega
  rw [hcapacity] at hrun
  exact ⟨k,by rw [stagePolynomial,Polynomial.eval_add]; omega,hrun⟩

theorem run (r : Registers) (master word : BitString) (gap capacity action limit : Nat) (right : List Symbol)
    (hc : required r≤capacity) (hn : measure r master word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape (setSymbol r 0) master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (setSymbol r 0) master (word++bits r) gap (capacity-(bits r).length) action right) := by
  obtain ⟨a,ha,middle,ht,heq⟩ := Repeat.bounded_runs_equiv stage 4 0
    (atStage r master word gap capacity action right) (stagePolynomial.eval limit) (by
      intro i _ hi
      obtain ⟨k,hk,hr⟩ := stage_run r master word gap capacity action limit right i hi hc hn
      exact ⟨k,hk,_,hr,Tape.TapeEquiv.refl _⟩)
  simp only [atStage,emitted,List.append_nil,List.length_nil,Nat.add_zero,Nat.sub_zero] at ht
  change Tape.TapeEquiv middle (TransitionIndexSetup.inputTape (setSymbol r 4) master (word++bits r) gap
    (capacity-((bits r).length+4)) action right) at heq
  have hemit := emitted_le r 4
  have hcap : 1≤capacity-((bits r).length+4) := by simp only [required,bits] at *; omega
  obtain ⟨b,hb,hu⟩ := TransitionSymbolRegister.reset_run (setSymbol r 4) master (word++bits r) gap
    (capacity-((bits r).length+4)) action right hcap
  have hsix := firstSix_le r
  have hreset := TransitionSymbolRegister.resetRuntime_le (setSymbol r 4) master (word++bits r) gap limit (by
    change master.length+gap+(TransitionSymbolRegister.firstSix r).sum+4+(word++bits r).length≤limit
    simp only [List.length_append]
    simp only [measure,required,bits] at *; omega)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionSymbolRegister.reset heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs repeated TransitionSymbolRegister.reset _ _ _ a b .accept ht hactual
  refine ⟨k,?_,actual,hr,?_⟩
  · rw [polynomial,Polynomial.eval_add,Polynomial.eval_scalarMul,Polynomial.eval_add]
    have hone : Polynomial.eval [1] limit=1 := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero]
    rw [hone]; omega
  · have hfree : capacity-((bits r).length+4)+4=capacity-(bits r).length := by omega
    change Tape.TapeEquiv actual (TransitionIndexSetup.inputTape (setSymbol r 0) master (word++bits r) gap
      (capacity-((bits r).length+4)+4) action right) at hphysical
    rw [hfree] at hphysical
    exact hphysical

theorem symbol_source (n old next width : Nat) (h : HaltState) (head : Nat) (s : Symbol) :
    TransitionHaltSource.bits (setSymbol (ofTransition old next width (.halted h : MachineState n) head .zero ⟨.halted h,.zero,.stay⟩)
      (Encoding.encodeSymbol s)) =
      CNFEncoding.clauses [TableauStep.term old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩] := by
  have he : TransitionHaltSource.synthetic (setSymbol (ofTransition old next width (.halted h : MachineState n) head .zero ⟨.halted h,.zero,.stay⟩)
      (Encoding.encodeSymbol s)) = TransitionHaltSource.synthetic (ofTransition old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩) := rfl
  unfold TransitionHaltSource.bits
  rw [he]
  exact TransitionHaltSource.source n old next width h head s

theorem source (n old next width : Nat) (h : HaltState) (head : Nat) :
    bits (ofTransition old next width (.halted h : MachineState n) head .zero ⟨.halted h,.zero,.stay⟩)=
      CNFEncoding.clauses (TableauStep.symbols.map fun s =>
        TableauStep.term old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩) := by
  have h0 := symbol_source n old next width h head .zero
  have h1 := symbol_source n old next width h head .one
  have h2 := symbol_source n old next width h head .blank
  have h3 := symbol_source n old next width h head .mark
  simp only [Encoding.encodeSymbol] at h0 h1 h2 h3
  simp only [bits,emitted,h0,h1,h2,h3,List.nil_append,TableauStep.symbols,List.map_cons,List.map_nil,
    CNFEncoding.clauses,List.append_nil,List.append_assoc]

def sourceSize (r : Registers) := (TransitionDecodedCycle.context r).sum+16
def workspacePolynomial : Polynomial := [1269,1988]

theorem required_bound (r : Registers) (limit : Nat) (hn : sourceSize r≤limit) :
    required r≤workspacePolynomial.eval limit := by
  have hrow (i : Nat) (hi : i<4) : TransitionHaltSource.required (setSymbol r i)≤316+497*limit := by
    have hctx := context_le r i
    have h := (TransitionHaltSource.bounds (setSymbol r i) [] 0 0 limit (by
      simp only [TransitionHaltSource.context,List.length_nil,Nat.add_zero]
      simp only [sourceSize] at hn; omega)).2
    simpa only [TransitionHaltSource.workspacePolynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm limit 497] using h
  have h0 := hrow 0 (by decide)
  have h1 := hrow 1 (by decide)
  have h2 := hrow 2 (by decide)
  have h3 := hrow 3 (by decide)
  simp only [required,reserved,workspacePolynomial,Polynomial.eval]; omega

end PNP.Intuitionistic.SATArithmetic.TransitionHaltRow
