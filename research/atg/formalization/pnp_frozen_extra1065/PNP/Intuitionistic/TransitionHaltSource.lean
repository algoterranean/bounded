import PNP.Intuitionistic.TransitionActionAdvance
import PNP.Intuitionistic.TransitionRegisterCycle

/-! Generate the stay-put alternative for a retained state and symbol without
looking up a running-state table row. Metadata is copied from the physical
seven-field context, then completely removed after generation. Specializing
the state to either halted state yields the frozen synthetic halt alternative. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHaltSource

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open UnaryFieldOutput

def synthetic (r : Registers) : Registers :=
  {r with nextState := r.oldState, writeSymbol := r.readSymbol, direction := 2}
def metadata (r : Registers) := [r.oldState,r.readSymbol,2]
def context := TransitionDecodedCycle.context

theorem context_synthetic (r : Registers) : context (synthetic r)=context r := rfl
theorem fields_eq (r : Registers) : context r++metadata r=fields (synthetic r) := rfl

def program : UnaryRegisterProgram.Program 7 :=
  .add ⟨5,by decide⟩ <| .save <|
  .add ⟨6,by decide⟩ <| .save <|
  .offset 2 <| .save .done
def prepare : TM 273 := UnaryRegisterProgram.machine program
def cleanup : TM 135 := through (UnaryBankClear.machine 3) 7
def body : TM 8384 := seq prepare (seq TransitionRegisterCycle.machine cleanup)
def machine : TM 8390 := seq TransitionActionAdvance.enter
  (seq (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit)
def bits (r : Registers) := TransitionRegisterCycle.bits (synthetic r)
def allocated (r : Registers) := r.oldState+r.readSymbol+5
def required (r : Registers) := allocated r+TransitionRegisterCycle.space (synthetic r)+1
def prepareRuntime (r : Registers) (written : Nat) :=
  UnaryRegisterProgram.runtime program (context r) 0 written
def cleanupRuntime (r : Registers) (written : Nat) :=
  UnaryBankClear.runtime (metadata r) 0 written+2*(context r).sum+28
def bodyRuntime (r : Registers) (written : Nat) :=
  prepareRuntime r written+TransitionRegisterCycle.runtime (synthetic r) written+
    cleanupRuntime r (written+(bits r).length)
def runtime (r : Registers) (master : BitString) (gap written : Nat) :=
  bodyRuntime r written+2*(master.length+gap)+6

theorem eval_program (r : Registers) :
    UnaryRegisterProgram.eval program (context r) 0=(fields (synthetic r),0) := by
  simp only [program,UnaryRegisterProgram.eval,UnaryFieldArithmetic.lookup,context,
    TransitionDecodedCycle.context,List.cons_append,List.nil_append,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,fields,before,synthetic,Nat.zero_add]
  rfl

theorem allocated_eq (r : Registers) :
    UnaryRegisterProgram.space program (context r) 0=allocated r := by
  have h := UnaryRegisterProgram.eval_measure program (context r) 0
  rw [eval_program,← fields_eq] at h
  simp only [List.sum_append_nat,List.length_append,metadata,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,allocated] at h ⊢
  omega

theorem prepare_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : allocated r+1≤capacity) :
    ∃ k, k≤prepareRuntime r word.length ∧
      steps prepare ⟨.running prepare.start,tape (context r) 0 word capacity left right⟩ k=
        ⟨.halted .accept,tape (fields (synthetic r)) 0 word (capacity-allocated r) left right⟩ := by
  obtain ⟨k,hk,ht⟩ := UnaryRegisterProgram.run program (context r) 0 word (capacity-allocated r-1) left right rfl
  rw [allocated_eq,eval_program,show allocated r+(capacity-allocated r-1)+1=capacity by omega,
    show capacity-allocated r-1+1=capacity-allocated r by omega] at ht
  exact ⟨k,hk,ht⟩

theorem cleanup_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : 1≤capacity) :
    ∃ k, k≤cleanupRuntime r word.length ∧
      steps cleanup ⟨.running cleanup.start,tape (fields (synthetic r)) 0 word capacity left right⟩ k=
        ⟨.halted .accept,tape (context r) 0 word (capacity+allocated r) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := UnaryBankClear.run (metadata r) 0 word (capacity-1) (frame (context r) left) right
  have hf : UnaryBankClear.freed (metadata r) 0=allocated r := by
    simp only [UnaryBankClear.freed,metadata,allocated,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega
  rw [hf,show capacity-1+1=capacity by omega,show capacity-1+allocated r+1=capacity+allocated r by omega] at ht
  obtain ⟨k,hk,hr⟩ := through_transform_run (UnaryBankClear.machine 3) (context r) (metadata r) [] 0 0 word word
    capacity (capacity+allocated r) left right a ht
  rw [fields_eq,List.append_nil] at hr
  exact ⟨k,by simpa only [show (context r).length=7 from rfl] using Nat.le_trans hk (Nat.add_le_add_right (Nat.add_le_add_right ha _) _),hr⟩

theorem bits_le_required (r : Registers) : (bits r).length+1≤required r := by
  have h := TransitionRegisterCycle.bits_le_space (synthetic r)
  simp only [required,TransitionRegisterCycle.space,bits]
  omega

theorem body_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : required r≤capacity) :
    ∃ k, k≤bodyRuntime r word.length ∧
      steps body ⟨.running body.start,tape (context r) 0 word capacity left right⟩ k=
        ⟨.halted .accept,tape (context r) 0 (word++bits r) (capacity-(bits r).length) left right⟩ := by
  have hb := TransitionRegisterCycle.bits_le_space (synthetic r)
  have hbs : (bits r).length≤TransitionRegisterCycle.space (synthetic r) := by
    simp only [TransitionRegisterCycle.space,bits]; omega
  have h0 : allocated r+1≤capacity := by simp only [required] at hc; omega
  have h1 : TransitionRegisterCycle.space (synthetic r)+1≤capacity-allocated r := by simp only [required] at hc; omega
  have h2 : 1≤capacity-allocated r-(bits r).length := by omega
  obtain ⟨a,ha,ht⟩ := prepare_run r word capacity left right h0
  obtain ⟨b,hb,hu⟩ := TransitionRegisterCycle.run_capacity (synthetic r) word (capacity-allocated r) left right h1
  obtain ⟨c,hc',hv⟩ := cleanup_run r (word++bits r) (capacity-allocated r-(bits r).length) left right h2
  have he : capacity-allocated r-(bits r).length+allocated r=capacity-(bits r).length := by omega
  rw [he] at hv
  obtain ⟨bc,hbc,hw⟩ := seq_bounded_runs TransitionRegisterCycle.machine cleanup _ _ _ b c .accept hu hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs prepare (seq TransitionRegisterCycle.machine cleanup) _ _ _ a bc .accept ht hw
  exact ⟨k,by simp only [bodyRuntime,List.length_append] at *; omega,hr⟩

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : required r≤capacity) :
    ∃ k, k≤runtime r master gap word.length ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master (word++bits r) gap (capacity-(bits r).length) action right⟩ := by
  let span := TransitionIndexSetup.span master gap
  let tail := TransitionIndexSetup.persistent action right
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have hd : MarkedFieldOutput.data [span] (data (context r) 0 word capacity tail)=
      TransitionIndexSetup.source r master word gap capacity action right := rfl
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1=
      ⟨.halted .accept,MarkedFieldOutput.tape [span] (data (context r) 0 word capacity tail) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,MarkedFieldOutput.tape,hd,hs] using
      TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,ht⟩ := body_run r word capacity (MarkedFieldOutput.frame [span] []) tail hc
  obtain ⟨b,hb,hu⟩ := MarkedFieldOutput.through_run body [span]
    (data (context r) 0 word capacity tail) (data (context r) 0 (word++bits r) (capacity-(bits r).length) tail) [] a
    (by intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap) ht
  have h1 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      MarkedFieldOutput.tape [span] (data (context r) 0 (word++bits r) (capacity-(bits r).length) tail) []⟩ 1=
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master (word++bits r) gap (capacity-(bits r).length) action right⟩ := by
    exact ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master (word++bits r) gap (capacity-(bits r).length) action right) []
  obtain ⟨c,hcc,hv⟩ := seq_bounded_runs (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit _ _ _ b 1 .accept hu h1
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter (seq (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit)
    _ _ _ 1 c .accept h0 hv
  refine ⟨k,?_,hr⟩
  simp only [MarkedFieldOutput.volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,span,TransitionIndexSetup.span,List.length_append,List.length_map,List.length_replicate] at hb
  simp only [runtime]; omega

theorem source (n old next width : Nat) (h : HaltState) (head : Nat) (s : Symbol) :
    bits (ofTransition old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩)=
      CNFEncoding.clauses [TableauStep.term old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩] := by
  have he : synthetic (ofTransition old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩)=
      ofTransition old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩ := rfl
  unfold bits
  rw [he]
  have ht := TransitionRegisterCycle.source_cons old next width (.halted h : MachineState n) head s ⟨.halted h,s,.stay⟩ []
  simpa only [CNFEncoding.clauses,List.append_nil,List.filter_cons,TableauStep.fits,Bool.true_eq,List.filter_nil,
    List.map_cons,List.map_nil,ite_true] using ht

def polynomial : Polynomial := Polynomial.add (UnaryRegisterProgram.polynomial program)
  (Polynomial.add (Polynomial.compose TransitionRegisterCycle.polynomial [0,2])
    (Polynomial.add (Polynomial.compose (UnaryBankClear.polynomial 3) [42,235]) [34,2]))
def workspacePolynomial : Polynomial := [316,497]

theorem bounds (r : Registers) (master : BitString) (gap written limit : Nat)
    (hn : (context r).sum+master.length+gap+written+12≤limit) :
    runtime r master gap written≤polynomial.eval limit ∧ required r≤workspacePolynomial.eval limit := by
  have hfields : (fields (synthetic r)).sum≤2*(context r).sum+2 := by
    rw [← fields_eq]
    simp only [List.sum_append_nat,metadata,context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]
    omega
  have hmeta : (metadata r).sum≤(context r).sum+2 := by
    simp only [metadata,context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]; omega
  have halloc : allocated r≤(context r).sum+5 := by
    simp only [allocated,context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]; omega
  have hp := (UnaryRegisterProgram.bounds program (context r) 0 written limit rfl (by
    change (context r).sum+7+0+written≤limit; omega)).1
  obtain ⟨hr,hs⟩ := TransitionRegisterCycle.bounds (synthetic r) written (2*limit) (by omega)
  have hbits := TransitionPreparedSource.bits_length_le (sourceRegisters (synthetic r))
  change (bits r).length≤9*(TransitionSourceBank.sources (synthetic r)).sum+28 at hbits
  have hsum := TransitionSourceBank.sources_sum_le (synthetic r)
  have hb : (bits r).length≤234*limit+37 := by omega
  have hc := UnaryBankClear.runtime_le (metadata r) 0 (written+(bits r).length) (235*limit+42) (by
    change (metadata r).sum+3+0+(written+(bits r).length)≤235*limit+42; omega)
  constructor
  · have h2 : Polynomial.eval [0,2] limit=2*limit := by simp [Polynomial.eval,Nat.mul_comm]
    have h235 : Polynomial.eval [42,235] limit=235*limit+42 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
    have hadd : Polynomial.eval [34,2] limit=2*limit+34 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
    simp only [polynomial,Polynomial.eval_add,Polynomial.eval_compose,h2,h235,hadd]
    change UnaryBankClear.runtime (metadata r) 0 (written+(bits r).length)≤(UnaryBankClear.polynomial 3).eval (235*limit+42) at hc
    simp only [runtime,bodyRuntime,cleanupRuntime,prepareRuntime]
    omega
  · simp only [TransitionRegisterCycle.spacePolynomial,Polynomial.eval] at hs
    simp only [required,workspacePolynomial,Polynomial.eval]
    omega

end PNP.Intuitionistic.SATArithmetic.TransitionHaltSource
