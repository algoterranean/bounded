import PNP.Intuitionistic.ParsedStepEntry
import PNP.Intuitionistic.BoundedSAT

/-! The full tableau constraint source, starting at an arbitrary raw input.
The existing counted transition traversal is now connected to actual parsing,
workspace allocation and entry. The terminal source marker and final CNF
writer/cleanup are subsequent operations. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepSource

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems Tape MarkedFieldOutput

def bits (M : EffNTM n) (input : BitString) (clock : Nat) :=
  ParsedRowSource.bits M input clock++TableauStepLoop.bits M 0 (ParsedFinalSource.rowWidth M input clock)
    (WindowHistory.width input clock) clock
def growth (M : EffNTM n) (input : BitString) (clock : Nat) :=
  TableauStepLoop.growth M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock
def consumed (M : EffNTM n) (input : BitString) (clock : Nat) :=
  TableauStepLoop.consumed M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock
def output (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  TransitionStateLoop.inputTape M (TableauStepLoop.position 0 n (WindowHistory.width input clock) clock)
    (TableauStepLoop.position (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock)
    (WindowHistory.width input clock) 0 0 (ParsedStepBudget.after input clock) (bits M input clock)
    (ParsedStepEntry.gap raw input M clock padding+growth M input clock)
    (ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)+1-consumed M input clock)
    (RemoteUnaryAppend.innerFrame clock (ParsedStepEntry.right raw input M clock padding (ParsedRowSource.bits M input clock)))
def machine : TM 115147 := seq ParsedStepEntry.machine TableauStepLoop.complete
def rawMachine := seq ParsedStepReservation.rawMachine machine
def sizePolynomial : Polynomial := [36,4]
def polynomial : Polynomial := Polynomial.add ParsedStepEntry.polynomial
  (Polynomial.compose TableauStepLoop.completePreparedPolynomial sizePolynomial)
def rawPolynomial : Polynomial := Polynomial.add ParsedStepReservation.polynomial
  (Polynomial.compose polynomial ParsedStepCapacity.outputPolynomial)

theorem size_bound (raw input word : BitString) (M : EffNTM n) (clock padding limit : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (h : volume (ParsedStepReservation.fields raw input M clock padding word)+64≤limit) :
    TableauStepLoop.preparedSize M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock
      (ParsedStepBudget.after input clock) word (ParsedStepEntry.gap raw input M clock padding)
      (ParsedStepBudget.capacity raw input M clock padding word+1)≤sizePolynomial.eval limit := by
  have hm := congrArg List.length (ParsedStepBudget.parsed_master raw input M clock hp)
  rw [List.length_append] at hm
  simp only [ParsedStepReservation.fields,ParsedStepReservation.before,StepContextPrepare.prepared,
    ParsedStepEntry.saved_eq,SourceReservation.outputFields,SourceReservation.source,
    volume_append,volume_cons,unary_volume,List.length_append,List.length_map,List.length_replicate,
    List.length_nil,show volume []=0 from rfl,StepContextPrepare.counts,List.sum_cons,List.sum_nil,
    ParsedStepReservation.following,List.sum_append_nat] at h
  simp only [TableauStepLoop.preparedSize,TableauStepLoop.sourceSize,TransitionHeadLoop.commonSize,
    TransitionStateLoop.commonSize,ParsedStepEntry.gap,MarkedFieldErase.freed,ParsedStepEntry.obsolete_length,
    sizePolynomial,Polynomial.eval]
  omega

theorem run (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) (hg : 31≤padding)
    (h : volume (ParsedStepReservation.fields raw input M clock padding (ParsedRowSource.bits M input clock))+64≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        ParsedStepReservation.output raw input M clock padding (ParsedRowSource.bits M input clock)⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (output raw input M clock padding) := by
  obtain ⟨a,ha,ht⟩ := ParsedStepEntry.run raw input (ParsedRowSource.bits M input clock) M clock padding
  rw [ParsedStepEntry.output_eq raw input _ M clock padding hp] at ht
  have hgap : 9≤ParsedStepEntry.gap raw input M clock padding := by
    simp only [ParsedStepEntry.gap]; omega
  have hcap := ParsedStepBudget.required_le raw input M clock padding (ParsedRowSource.bits M input clock) hp
  obtain ⟨b,hb,actual,hu,he⟩ := TableauStepLoop.complete_run_prepared M 0 (ParsedFinalSource.rowWidth M input clock)
    (WindowHistory.width input clock) clock (ParsedStepBudget.after input clock) (ParsedRowSource.bits M input clock)
    (ParsedStepEntry.gap raw input M clock padding)
    (ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)+1)
    (sizePolynomial.eval limit) (ParsedStepEntry.right raw input M clock padding (ParsedRowSource.bits M input clock))
    hgap (by omega) (size_bound raw input _ M clock padding limit hp h)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedStepEntry.machine TableauStepLoop.complete _ _ _ a b .accept ht hu
  have hb' := ParsedStepEntry.runtime_le raw input _ M clock padding limit h
  refine ⟨k,?_,actual,hr,he⟩
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_compose]
  omega

theorem rawPolynomial_eval (size : Nat) : rawPolynomial.eval size=ParsedStepReservation.polynomial.eval size+
    polynomial.eval (ParsedStepCapacity.outputPolynomial.eval size) := by
  rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (output raw input M clock padding) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedStepReservation.raw_parsed_run raw input clock M hp
  have hs := ParsedStepReservation.parsed_output_size raw input M clock padding hp hframe
  rw [ParsedStepReservation.fields_length] at hs
  obtain ⟨b,hb,out,hu,he'⟩ := run raw input M clock padding (ParsedStepCapacity.outputPolynomial.eval raw.length) hp hgap hs
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedStepReservation.rawMachine machine _ _ _ a b .accept ht hv
  exact ⟨padding,hgap,hframe,k,by rw [rawPolynomial_eval]; omega,actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedStepReservation.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedStepReservation.rawMachine machine _ _ a ht
  exact ⟨k,by rw [rawPolynomial_eval]; omega,hr⟩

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

theorem source_eq (M : EffNTM n) (input : BitString) (clock : Nat) :
    bits M input clock++SystemWriter.source []=SystemWriter.source (BoundedSAT.system M input clock) := by
  rw [bits,ParsedFinalSource.rowWidth,List.append_assoc,TableauStepLoop.history_source,ParsedRowSource.source_eq]
  simp only [BoundedSAT.system,TableauHistory.constraints,List.append_nil]

def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  TableauClockBody.fields
    (TransitionStateLoop.registers (TableauStepLoop.position 0 n (WindowHistory.width input clock) clock)
      (TableauStepLoop.position (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock)
      n (WindowHistory.width input clock) 0 0)
    raw (bits M input clock) (ParsedStepEntry.gap raw input M clock padding+growth M input clock)
    (ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)+1-consumed M input clock)++
    unary (clock::ParsedStepEntry.retained raw input M clock padding (ParsedRowSource.bits M input clock))

theorem fields_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (fields raw input M clock padding).length=38 := by
  simp only [fields,List.length_append,TableauClockBody.fields_length,unary_length,List.length_cons,
    ParsedStepEntry.retained,List.length_nil,MarkedPolynomial.intermediates_length]
  rfl

theorem fields_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    FixedFrameScan.Clean (fields raw input M clock padding) :=
  clean_append (TableauClockBody.fields_clean _ _ _ _ _) (unary_clean _)

theorem output_eq (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    output raw input M clock padding=SegmentScan.fromRight [.mark]
      (data (fields raw input M clock padding) (RemoteAdd.suffix 0 [] 0 [])) := by
  simp only [fields,data_append,TableauClockBody.data_eq,output,TransitionStateLoop.inputTape,
    TransitionIndexSetup.inputTape,ParsedStepEntry.right,unary,List.map_cons,data,RemoteUnaryAppend.innerFrame,
    ←ParsedStepBudget.parsed_master raw input M clock hp]

theorem consumed_le (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    consumed M input clock≤ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock) :=
  Nat.le_trans (TableauStepLoop.consumed_le M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock)
    (ParsedStepBudget.required_le raw input M clock padding _ hp)

private theorem bank_measure (master word added : BitString) (obsolete : List (List Symbol)) (tail : List Nat)
    (padding row states width position count capacity growth : Nat) (hc : added.length+2*position≤capacity) :
    volume (TableauClockBody.fields (TransitionStateLoop.registers position (row+position) states width 0 0)
      master (word++added) (padding+MarkedFieldErase.freed obsolete+growth)
      (capacity+1-(added.length+2*position))++unary (count::tail))=
    volume (((master.map bitToSymbol++List.replicate padding .blank)::obsolete)++
      unary (StepContextPrepare.counts row states width)++[[]]++
      SourceReservation.outputFields word (0::count::tail) capacity)+obsolete.length+growth := by
  simp only [volume_append,TableauClockBody.fields_volume,unary_volume,List.sum_cons,
    TransitionDecodedCycle.context,TransitionStateLoop.registers,List.sum_nil,List.length_append,
    MarkedFieldErase.freed,volume_cons,SourceReservation.outputFields,SourceReservation.source,
    List.length_map,List.length_replicate,List.length_nil,show volume []=0 from rfl,StepContextPrepare.counts]
  omega

theorem fields_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    volume (fields raw input M clock padding)+38=
      volume (ParsedStepReservation.fields raw input M clock padding (ParsedRowSource.bits M input clock))+64+growth M input clock := by
  have hc := consumed_le raw input M clock padding hp
  simp only [consumed,TableauStepLoop.consumed,Nat.mul_assoc] at hc
  have hb := bank_measure raw (ParsedRowSource.bits M input clock)
    (TableauStepLoop.bits M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock)
    (ParsedStepEntry.obsolete raw input M clock padding)
    (ParsedStepEntry.retained raw input M clock padding (ParsedRowSource.bits M input clock))
    padding (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock)
    (clock*TableauHistory.rowWidth n (WindowHistory.width input clock)) clock
    (ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)) (growth M input clock) hc
  have he : volume (fields raw input M clock padding)=
      volume (ParsedStepReservation.fields raw input M clock padding (ParsedRowSource.bits M input clock))+26+growth M input clock := by
    simpa only [fields,bits,TableauStepLoop.position,Nat.zero_add,ParsedStepEntry.gap,
      consumed,TableauStepLoop.consumed,Nat.mul_assoc,ParsedStepReservation.fields,ParsedStepReservation.before,
      StepContextPrepare.prepared,ParsedStepEntry.saved_eq,List.append_assoc,ParsedStepReservation.following,
      ParsedStepEntry.retained,List.cons_append,List.nil_append,ParsedStepEntry.obsolete_length] using hb
  rw [he]
  omega

def growthPolynomial : Polynomial := Polynomial.compose TableauStepLoop.growthPolynomial ParsedStepWorkspace.expansion
def outputPolynomial : Polynomial := Polynomial.add ParsedStepCapacity.outputPolynomial growthPolynomial

theorem growth_raw_le (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    growth M input clock≤growthPolynomial.eval raw.length := by
  have hs := ParsedStepBudget.source_size_bound raw input M clock padding (ParsedRowSource.bits M input clock)
    (ParsedStepBudget.after input clock) (ParsedStepBudget.parsed_master raw input M clock hp)
  have hb := ParsedStepWorkspace.parsed_output_size raw input M clock padding hp hframe
  have hg := (TableauStepLoop.data_bounds M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock)
    clock (ParsedStepBudget.after input clock) (ParsedStepBudget.footprint raw input M clock padding (ParsedRowSource.bits M input clock)) hs).1
  exact Nat.le_trans hg (by
    rw [growthPolynomial,Polynomial.eval_compose]
    exact Polynomial.eval_mono TableauStepLoop.growthPolynomial hb)

theorem parsed_output_size (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (fields raw input M clock padding)+(fields raw input M clock padding).length≤outputPolynomial.eval raw.length := by
  have hs := ParsedStepReservation.parsed_output_size raw input M clock padding hp hframe
  rw [ParsedStepReservation.fields_length] at hs
  have hg := growth_raw_le raw input M clock padding hp hframe
  rw [fields_length,fields_measure raw input M clock padding hp,outputPolynomial,Polynomial.eval_add]
  omega

end PNP.Intuitionistic.SATArithmetic.ParsedStepSource
