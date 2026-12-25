import PNP.Intuitionistic.InitialPinPrepare

/-! Connect the exact raw-instance parser to initial-pin generation. The
single fixed machine reads the actual machine headers, clock and binary
input, prepares and copies their fields, and emits the frozen first source
constraint. The remaining system constraints and final cleanup are separate. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedInitialPin

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput PNP.TM.SegmentScan

def retreat : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted .accept,s,.left⟩
def entry : TM 3 := seq retreat (FixedFrameScan.rightMachine 1)
def prepare := seq entry InitialPinPrepare.machine
def rawPrepare := seq ParsedMachineRegisters.rawMachine prepare
def rawMachine := seq rawPrepare InitialPinSource.machine

def masterFrame (raw : BitString) (padding : Nat) : List Symbol :=
  (ParsedMachineRegisters.span raw padding).reverse++[.mark]
def preparedFrame (raw input : BitString) (states start clock padding : Nat) : List Symbol :=
  InitialPinPrepare.frame states start input clock (masterFrame raw padding)
def finalFrame (raw input : BitString) (M : EffNTM n) (clock padding : Nat) : List Symbol :=
  InitialPinSource.frame M input clock (preparedFrame raw input n M.start.val clock padding)

theorem entry_run (field rest left : List Symbol) (hc : ∀ s∈field, s≠.mark) :
    ∃ k, k≤field.length+3 ∧
      steps entry ⟨.running entry.start,fromRight (.mark::left) (field++ .mark::rest)⟩ k=
        ⟨.halted .accept,FramedSourceLoop.marked rest (field.reverse++ .mark::left)⟩ := by
  have ht : steps retreat ⟨.running retreat.start,fromRight (.mark::left) (field++ .mark::rest)⟩ 1=
      ⟨.halted .accept,MarkedFieldOutput.tape [field] rest left⟩ := by cases field <;> rfl
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs retreat (FixedFrameScan.rightMachine 1) _ _ _ 1 (field.length+2) .accept ht
    (MarkedFieldOutput.inward_run field rest left hc)
  exact ⟨k,by omega,hr⟩

theorem layout_entry (raw input : BitString) (counts : List Nat) (padding capacity : Nat) :
    ∃ k, k≤raw.length+padding+3 ∧
      steps entry ⟨.running entry.start,ParsedMachineRegisters.layout raw input counts padding [] capacity []⟩ k=
        ⟨.halted .accept,BinarySpan.tape input (UnaryFieldOutput.data counts 0 [] capacity []) (masterFrame raw padding)⟩ := by
  obtain ⟨k,hk,ht⟩ := entry_run (ParsedMachineRegisters.span raw padding)
    (MarkedFieldOutput.data [input.map bitToSymbol] (UnaryFieldOutput.data counts 0 [] capacity [])) [] (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide)
  refine ⟨k,by simpa only [ParsedMachineRegisters.span,List.length_append,List.length_map,List.length_replicate] using hk,?_⟩
  simpa only [ParsedMachineRegisters.layout,ParsedWorkspaceCleanup.outputTape,ParsedMachineRegisters.span,
    List.append_assoc,masterFrame] using ht

def entryPolynomial : Polynomial := [1603,640,64]
def parameterPolynomial : Polynomial := [16,7]
def preparePolynomial : Polynomial := Polynomial.add ParsedMachineRegisters.rawPolynomial
  (Polynomial.add entryPolynomial (Polynomial.compose InitialPinPrepare.polynomial parameterPolynomial))
def rawPolynomial : Polynomial := Polynomial.add preparePolynomial
  (Polynomial.compose InitialPinSource.polynomial parameterPolynomial)

theorem entryPolynomial_eval (length : Nat) : entryPolynomial.eval length=64*(length+5)*(length+5)+3 := by
  simp only [entryPolynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,
    Nat.mul_comm,Nat.mul_left_comm,Nat.reduceMul]
  omega

theorem parsed_parameters (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    (InitialPinRegisters.original n M.start.val input clock).sum+8+input.length≤parameterPolynomial.eval raw.length ∧
      n+clock+input.length≤parameterPolynomial.eval raw.length := by
  have hi := ParsedInstanceFields.parsed_size raw input clock ⟨n,M⟩ hp
  obtain ⟨rest,hr⟩ := ParsedMachineRegisters.raw_headers raw input clock M hp
  have hl := congrArg List.length hr
  simp only [ParsedHeaderCopy.header,List.length_append,PrefixCode.encodeNat_length] at hl
  simp only [InitialPinRegisters.original,ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
    WindowHistory.width,List.sum_append_nat,List.sum_cons,List.sum_nil,parameterPolynomial,Polynomial.eval]
  omega

theorem raw_prepared_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤preparePolynomial.eval raw.length ∧ ∃ actual,
        steps rawPrepare (initConfig rawPrepare raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (InitialPinSource.inputTape M input clock 0 (preparedFrame raw input n M.start.val clock padding) []) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedMachineRegisters.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,hu⟩ := layout_entry raw input (InitialPinRegisters.original n M.start.val input clock) padding 0
  obtain ⟨c,hc,out,hv,he'⟩ := InitialPinPrepare.run_blank_tail n M.start.val input clock (masterFrame raw padding)
  obtain ⟨d,hd,hw⟩ := seq_bounded_runs entry InitialPinPrepare.machine _ _ _ b c .accept hu hv
  obtain ⟨actual,hz,he''⟩ := run_of_tapeEquiv prepare he hw
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedMachineRegisters.rawMachine prepare _ _ _ a d .accept ht hz
  have hs := ParsedInstanceFields.parsed_span raw input clock ⟨n,M⟩ hp
  rw [ParsedInstanceFields.output_span] at hs
  have heBound : b≤entryPolynomial.eval raw.length := by rw [entryPolynomial_eval]; omega
  have hcBound := (InitialPinPrepare.bounds n M.start.val input clock (parameterPolynomial.eval raw.length)
    (parsed_parameters raw input clock M hp).1).1
  refine ⟨padding,hgap,hframe,k,?_,actual,hr,he''.trans he'⟩
  rw [preparePolynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_compose]
  omega

theorem raw_prepared_reject (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤preparePolynomial.eval raw.length ∧
      steps rawPrepare (initConfig rawPrepare raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedMachineRegisters.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedMachineRegisters.rawMachine prepare _ _ a ht
  exact ⟨k,by rw [preparePolynomial,Polynomial.eval_add]; omega,hr⟩

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (layout (TableauHistory.rowWidth n (WindowHistory.width input clock)) (InitialPinSource.bits M input clock) 0
            (finalFrame raw input M clock padding) []) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := raw_prepared_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := InitialPinSource.run_blank_tail M input clock
    (preparedFrame raw input n M.start.val clock padding)
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv InitialPinSource.machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs rawPrepare InitialPinSource.machine _ _ _ a b .accept ht hv
  have hbBound := InitialPinSource.runtime_le M input clock (parameterPolynomial.eval raw.length)
    (parsed_parameters raw input clock M hp).2
  exact ⟨padding,hgap,hframe,k,by rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]; omega,
    actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := raw_prepared_reject raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject rawPrepare InitialPinSource.machine _ _ a ht
  exact ⟨k,by rw [rawPolynomial,Polynomial.eval_add]; omega,hr⟩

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
  rw [show rawPolynomial.eval raw.length=k+(rawPolynomial.eval raw.length-k) by omega,steps_add,steps_of_halted hh]
  exact hh

end PNP.Intuitionistic.SATArithmetic.ParsedInitialPin
