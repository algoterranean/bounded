import PNP.Intuitionistic.ParsedHeaderCopy

/-! The raw frontend now exposes every input quantity for tableau preparation:
binary input, input length, clock, window/initial-row counts, machine state
count and start state. The master is unchanged and validation workspace is a
blank gap in its field. No register value is compiled into the finite control. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedMachineRegisters

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.SegmentScan PNP.TM.FramedOutput
open MarkedFieldOutput

def fields (states start : Nat) (input : BitString) (clock : Nat) : List Nat :=
  ParsedWindowRegisters.fields input clock++[states,start]
def span (rest : BitString) (padding : Nat) : List Symbol := rest.map bitToSymbol++List.replicate padding .blank
def middle (rest input : BitString) (clock padding : Nat) : List (List Symbol) :=
  [span rest padding,input.map bitToSymbol]++unary (ParsedWindowRegisters.fields input clock)
def layout (raw input : BitString) (counts : List Nat) (padding : Nat) (word : BitString)
    (capacity : Nat) (right : List Symbol) : Tape :=
  ParsedWorkspaceCleanup.outputTape raw padding
    (data [input.map bitToSymbol] (UnaryFieldOutput.data counts 0 word capacity right))

def machine : TM 227 := ParsedHeaderCopy.machine
def rawMachine : TM 1502 := seq ParsedWorkspaceCleanup.rawMachine machine

theorem middle_length (rest input : BitString) (clock padding : Nat) :
    (middle rest input clock padding).length=8 := by
  simp only [middle,List.length_append,List.length_cons,List.length_nil,unary_length,ParsedWindowRegisters.fields]

theorem middle_volume (rest input : BitString) (clock padding : Nat) :
    volume (middle rest input clock padding)=rest.length+padding+4*input.length+6*clock+8 := by
  simp only [middle,volume_append,volume_cons,unary_volume,span,List.length_map,List.length_append,List.length_replicate,
    ParsedWindowRegisters.fields,WindowHistory.width,List.sum_cons,List.sum_nil]
  simp only [show volume []=0 from rfl]
  omega

theorem middle_clean (rest input : BitString) (clock padding : Nat) : FixedFrameScan.Clean (middle rest input clock padding) := by
  apply clean_append _ (unary_clean _)
  intro f hf s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide

theorem input_layout (states start : Nat) (rest input word : BitString) (clock padding capacity : Nat) (right : List Symbol) :
    ParsedHeaderCopy.inputTape states start (middle rest input clock padding) word capacity [] right =
      layout (ParsedHeaderCopy.header states start++rest) input (ParsedWindowRegisters.fields input clock)
        padding word capacity right := by
  simp only [ParsedHeaderCopy.inputTape,middle,layout,ParsedWorkspaceCleanup.outputTape,data,
    unary_data,span,List.map_append,List.append_assoc,List.cons_append,List.nil_append]

theorem output_layout (states start : Nat) (rest input word : BitString) (clock padding capacity : Nat) (right : List Symbol) :
    ParsedHeaderCopy.inputTape states start (ParsedHeaderCopy.copied states start (middle rest input clock padding))
      word capacity [] right =
        layout (ParsedHeaderCopy.header states start++rest) input (fields states start input clock)
          padding word capacity right := by
  simp only [ParsedHeaderCopy.inputTape,ParsedHeaderCopy.copied,middle,layout,ParsedWorkspaceCleanup.outputTape,
    fields,←unary_data,List.append_assoc,List.cons_append,List.nil_append,data_append,data,
    unary,List.map_cons,List.map_nil,span,List.map_append]

theorem run_blank_tail (states start : Nat) (rest input word : BitString) (clock padding : Nat) :
    ∃ k, k≤ParsedHeaderCopy.runtime states start (middle rest input clock padding) word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        layout (ParsedHeaderCopy.header states start++rest) input (ParsedWindowRegisters.fields input clock) padding word 0 []⟩ k =
          ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
            (layout (ParsedHeaderCopy.header states start++rest) input (fields states start input clock) padding word 0 []) := by
  obtain ⟨k,hk,actual,ht,he⟩ := ParsedHeaderCopy.run_blank_tail states start (middle rest input clock padding) word []
    (middle_length rest input clock padding) (middle_clean rest input clock padding)
  rw [input_layout] at ht
  rw [output_layout] at he
  exact ⟨k,hk,actual,ht,he⟩

theorem raw_headers (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ rest, raw=ParsedHeaderCopy.header n M.start.val++rest := by
  have h := UniversalBoundedNP.instanceCode.reconstruct raw (⟨n,M⟩,input,clock) [] hp
  simp only [List.append_nil] at h
  rw [←h]
  refine ⟨(UniversalBoundedNP.rowCode n).list.encode (List.ofFn (UniversalBoundedNP.rowOf M))++
    (PrefixCode.bits.prod PrefixCode.nat).encode (input,clock),?_⟩
  simp only [UniversalBoundedNP.instanceCode,PrefixCode.prod,UniversalBoundedNP.machineCode,
    UniversalBoundedNP.encodeMachine,ParsedHeaderCopy.header,List.append_assoc]

def expansion : Polynomial := [1618,647,64]
def rawPolynomial : Polynomial := Polynomial.add ParsedWorkspaceCleanup.rawPolynomial
  (Polynomial.compose ParsedHeaderCopy.polynomial expansion)

theorem expansion_eval (length : Nat) : expansion.eval length=64*(length+5)*(length+5)+7*length+18 := by
  simp only [expansion,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,
    Nat.mul_comm,Nat.mul_left_comm,Nat.reduceMul]
  omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (layout raw input (fields n M.start.val input clock) padding [] 0 []) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedWorkspaceCleanup.raw_parsed_run raw input clock ⟨n,M⟩ hp
  obtain ⟨rest,hrest⟩ := raw_headers raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail n M.start.val rest input [] clock padding
  rw [←hrest] at hu he'
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedWorkspaceCleanup.rawMachine machine _ _ _ a b .accept ht hv
  have hs := ParsedInstanceFields.parsed_span raw input clock ⟨n,M⟩ hp
  rw [ParsedInstanceFields.output_span] at hs
  have hi := ParsedInstanceFields.parsed_size raw input clock ⟨n,M⟩ hp
  have hl := congrArg List.length hrest
  simp only [ParsedHeaderCopy.header,List.length_append,PrefixCode.encodeNat_length] at hl
  have hb' := ParsedHeaderCopy.runtime_le n M.start.val (middle rest input clock padding) 0 (expansion.eval raw.length)
    (by rw [middle_volume,middle_length,expansion_eval]; omega)
  refine ⟨padding,hgap,hframe,k,?_,actual,hr,he''.trans he'⟩
  simp only [List.length_nil] at hb
  rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]
  omega

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k =
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedWorkspaceCleanup.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedWorkspaceCleanup.rawMachine machine _ _ a ht
  exact ⟨k,by simp only [rawPolynomial,Polynomial.eval_add]; omega,hr⟩

theorem polynomial_time : polyTime rawMachine := by
  refine ⟨rawPolynomial,?_⟩
  intro raw
  have hrun : ∃ k, k≤rawPolynomial.eval raw.length ∧ (steps rawMachine (initConfig rawMachine raw) k).IsHalted := by
    cases hp : InstanceSyntax.parse raw with
    | none =>
        obtain ⟨k,hk,ht⟩ := raw_reject_run raw hp
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
    | some value =>
        obtain ⟨⟨n,M⟩,input,clock⟩ := value
        obtain ⟨_,_,_,k,hk,_,ht,_⟩ := raw_parsed_run raw input clock M
          ((InstanceSyntax.parse_spec raw (⟨n,M⟩,input,clock)).mp hp)
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
  obtain ⟨k,hk,hh⟩ := hrun
  change (steps rawMachine (initConfig rawMachine raw) (rawPolynomial.eval raw.length)).IsHalted
  rw [show rawPolynomial.eval raw.length=k+(rawPolynomial.eval raw.length-k) by omega,
    steps_add,steps_of_halted hh]
  exact hh

end PNP.Intuitionistic.SATArithmetic.ParsedMachineRegisters
