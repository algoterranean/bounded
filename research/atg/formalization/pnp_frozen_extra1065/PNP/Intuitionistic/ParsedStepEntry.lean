import PNP.Intuitionistic.ParsedStepReservation

/-! Erase the obsolete frontend bank into the preserved master gap and enter
the existing adjacent-row traversal at its exact physical input tape. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepEntry

open PNP.Strings PNP.TM PNP.Complexity Tape MarkedFieldOutput FixedFrameScan

def obsolete (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  (StepContextPrepare.saved (ParsedStepWorkspace.bank raw input M clock padding)
    (ParsedStepWorkspace.variables M input clock)).tail
def gap (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  padding+MarkedFieldErase.freed (obsolete raw input M clock padding)
def retained (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  [ParsedStepWorkspace.variables M input clock,ParsedStepBudget.footprint raw input M clock padding word]++
    MarkedPolynomial.intermediates ParsedStepCapacity.reservation (ParsedStepBudget.footprint raw input M clock padding word)
def right (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  data (unary (retained raw input M clock padding word)) (RemoteAdd.suffix 0 [] 0 [])
def rest (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  data (unary (StepContextPrepare.counts (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock))++
    [[]]++SourceReservation.outputFields word (ParsedStepReservation.following raw input M clock padding word)
      (ParsedStepBudget.capacity raw input M clock padding word)) (RemoteAdd.suffix 0 [] 0 [])
def output (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  SegmentScan.fromRight [.mark] ((raw.map bitToSymbol++List.replicate (gap raw input M clock padding) .blank)++
    .mark::rest raw input M clock padding word)
def machine : TM 58 := seq (MarkedFieldErase.compact 26) ThreeIndexSetup.exit
def runtime (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  MarkedFieldErase.compactRuntime raw padding (obsolete raw input M clock padding)+1

theorem saved_eq (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    StepContextPrepare.saved (ParsedStepWorkspace.bank raw input M clock padding)
      (ParsedStepWorkspace.variables M input clock)=
      (raw.map bitToSymbol++List.replicate padding .blank)::obsolete raw input M clock padding := rfl

theorem obsolete_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (obsolete raw input M clock padding).length=26 := by
  have h := StepContextPrepare.saved_length (ParsedStepWorkspace.bank raw input M clock padding)
    (ParsedStepWorkspace.variables M input clock)
  rw [saved_eq] at h
  simp only [List.length_cons,ParsedStepWorkspace.bank,ParsedRowSource.fields_length] at h
  omega

theorem obsolete_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    Clean (obsolete raw input M clock padding) := by
  have h := clean_append (ParsedRowSource.fields_clean raw input M clock padding)
    (unary_clean [ParsedStepWorkspace.variables M input clock])
  change Clean (StepContextPrepare.saved _ _) at h
  rw [saved_eq] at h
  exact fun f hf => h f (List.mem_cons_of_mem _ hf)

theorem input_eq (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ParsedStepReservation.output raw input M clock padding word=
      tape ((raw.map bitToSymbol++List.replicate padding .blank)::obsolete raw input M clock padding)
        (rest raw input M clock padding word) [] := by
  simp only [ParsedStepReservation.output,ParsedStepReservation.fields,ParsedStepReservation.before,
    StepContextPrepare.prepared,saved_eq,List.append_assoc,tape,data_append,rest]

theorem run (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤runtime raw input M clock padding ∧
      steps machine ⟨.running machine.start,ParsedStepReservation.output raw input M clock padding word⟩ k=
        ⟨.halted .accept,output raw input M clock padding word⟩ := by
  obtain ⟨a,ha,ht⟩ := MarkedFieldErase.compact_run (obsolete raw input M clock padding) raw padding
    (rest raw input M clock padding word) [] (obsolete_clean raw input M clock padding)
  rw [obsolete_length,←input_eq] at ht
  have hu := ThreeIndexSetup.exit_run
    ((raw.map bitToSymbol++List.replicate (gap raw input M clock padding) .blank)++ .mark::rest raw input M clock padding word) []
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldErase.compact 26) ThreeIndexSetup.exit _ _ _ a 1 .accept ht hu
  exact ⟨k,by simp only [runtime]; omega,hr⟩

theorem output_eq (raw input word : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    output raw input M clock padding word=
      TransitionStateLoop.inputTape M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) 0 0
        (ParsedStepBudget.after input clock) word (gap raw input M clock padding)
        (ParsedStepBudget.capacity raw input M clock padding word+1)
        (RemoteUnaryAppend.innerFrame clock (right raw input M clock padding word)) := by
  have hmaster := ParsedStepBudget.parsed_master raw input M clock hp
  simp only [output,rest,TransitionStateLoop.inputTape,TransitionStateLoop.registers,
    TransitionIndexSetup.inputTape,TransitionIndexSetup.source,TransitionIndexSetup.span,
    TransitionIndexSetup.persistent,TransitionDecodedCycle.context,UnaryFieldOutput.data,
    SourceReservation.outputFields,SourceReservation.source,ParsedStepReservation.following,
    right,retained,StepContextPrepare.counts,data_append,data,unary,List.map_cons,List.map_nil,
    List.map_append,RemoteUnaryAppend.innerFrame,RemoteAdd.suffix,List.replicate_zero,List.nil_append,
    List.append_assoc,←hmaster]

theorem erased_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    raw.length+padding+volume (obsolete raw input M clock padding)+26=
      volume (ParsedStepWorkspace.bank raw input M clock padding)+ParsedStepWorkspace.variables M input clock+26 := by
  have h := StepContextPrepare.saved_volume (ParsedStepWorkspace.bank raw input M clock padding)
    (ParsedStepWorkspace.variables M input clock)
  rw [saved_eq] at h
  simp only [volume_cons,List.length_append,List.length_map,List.length_replicate] at h
  omega

def polynomial : Polynomial := [6,3]

theorem runtime_le (raw input word : BitString) (M : EffNTM n) (clock padding limit : Nat)
    (h : volume (ParsedStepReservation.fields raw input M clock padding word)+64≤limit) :
    runtime raw input M clock padding≤polynomial.eval limit := by
  have hf : raw.length+padding+volume (obsolete raw input M clock padding)+26≤limit := by
    simp only [ParsedStepReservation.fields,ParsedStepReservation.before,StepContextPrepare.prepared,
      volume_append,StepContextPrepare.saved_volume] at h
    rw [erased_measure]
    omega
  have hb := MarkedFieldErase.compactRuntime_le raw padding (obsolete raw input M clock padding) limit
    (by rw [obsolete_length]; exact hf)
  simp only [runtime,polynomial,MarkedFieldErase.compactPolynomial,Polynomial.eval] at *
  omega

end PNP.Intuitionistic.SATArithmetic.ParsedStepEntry
