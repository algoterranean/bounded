import PNP.Intuitionistic.ParsedStepCapacity
import PNP.TM.SourceReservation

/-! Raw instances now have real blank capacity adjoining the generated
initial/final/valid-row source. All saved context and arithmetic fields are
retained. Obsolete-prefix erasure and step-loop entry remain to be connected. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepReservation

open PNP.Strings PNP.TM PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def before (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  StepContextPrepare.prepared (ParsedStepWorkspace.bank raw input M clock padding)
    (ParsedStepWorkspace.variables M input clock) (ParsedFinalSource.rowWidth M input clock) n
      (WindowHistory.width input clock)++[[]]
def following (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  [0,clock,ParsedStepWorkspace.variables M input clock,ParsedStepBudget.footprint raw input M clock padding word]++
    MarkedPolynomial.intermediates ParsedStepCapacity.reservation (ParsedStepBudget.footprint raw input M clock padding word)
def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  before raw input M clock padding++SourceReservation.outputFields word (following raw input M clock padding word)
    (ParsedStepBudget.capacity raw input M clock padding word)
def output (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  tape (fields raw input M clock padding word) (RemoteAdd.suffix 0 [] 0 []) []
def machine := SourceReservation.bankMachine 35 28
def rawMachine := seq ParsedStepCapacity.rawMachine machine
def runtime (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  SourceReservation.bankRuntime (before raw input M clock padding) word (following raw input M clock padding word)
    (ParsedStepBudget.capacity raw input M clock padding word) 0

theorem before_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (before raw input M clock padding).length=35 := by
  simp only [before,List.length_append,List.length_cons,List.length_nil,StepContextPrepare.prepared_length,
    ParsedStepWorkspace.bank,ParsedRowSource.fields_length]
theorem before_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    Clean (before raw input M clock padding) := clean_append
      (StepContextPrepare.prepared_clean _ _ _ _ _ (ParsedRowSource.fields_clean raw input M clock padding)) (unary_clean [0])
theorem following_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (following raw input M clock padding word).length=28 := by
  simp only [following,List.length_append,List.length_cons,List.length_nil,MarkedPolynomial.intermediates_length]
  rfl

theorem input_fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    ParsedStepCapacity.fields raw input M clock padding word=
      before raw input M clock padding++SourceReservation.inputFields word (following raw input M clock padding word) := by
  rw [ParsedStepCapacity.fields,MarkedPolynomial.fields_eq]
  simp only [ParsedStepCapacity.bank,ParsedStepWorkspace.fields,StepWorkspacePrepare.prepared_eq,
    before,StepContextPrepare.prepared,StepContextPrepare.saved,StepContextPrepare.counts,
    SourceReservation.inputFields,following,unary,List.map_cons,List.map_nil,
    List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append]

theorem run_blank_tail (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤runtime raw input M clock padding word ∧ ∃ actual,
      steps machine ⟨.running machine.start,ParsedStepCapacity.output raw input M clock padding word⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (output raw input M clock padding word) := by
  obtain ⟨k,hk,actual,ht,he⟩ := SourceReservation.bank_run_blank_tail (before raw input M clock padding) word
    (following raw input M clock padding word) (ParsedStepBudget.capacity raw input M clock padding word) [] []
    (before_clean raw input M clock padding)
  rw [before_length,following_length,←input_fields] at ht
  exact ⟨k,hk,actual,ht,he⟩

theorem fields_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word).length=64 := by
  simp only [fields,SourceReservation.outputFields,List.length_append,List.length_cons,List.length_nil,
    unary_length,before_length,following_length]
theorem fields_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    Clean (fields raw input M clock padding word) := by
  apply clean_append (before_clean raw input M clock padding)
  apply clean_append _ (unary_clean _)
  intro f hf; simp only [List.mem_singleton] at hf; subst f
  exact SourceReservation.source_clean _ _

theorem output_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    volume (fields raw input M clock padding word)+(fields raw input M clock padding word).length=
      volume (ParsedStepCapacity.fields raw input M clock padding word)+
        (ParsedStepCapacity.fields raw input M clock padding word).length+ParsedStepBudget.capacity raw input M clock padding word := by
  rw [input_fields]
  simp only [fields,volume_append,List.length_append]
  have h := SourceReservation.output_measure word (following raw input M clock padding word)
    (ParsedStepBudget.capacity raw input M clock padding word)
  omega

theorem runtime_le (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat) (word : BitString)
    (h : volume (ParsedStepCapacity.fields raw input M clock padding word)+
      (ParsedStepCapacity.fields raw input M clock padding word).length+
      ParsedStepBudget.capacity raw input M clock padding word≤limit) :
    runtime raw input M clock padding word≤SourceReservation.bankPolynomial.eval limit := by
  rw [input_fields,volume_append,List.length_append] at h
  have hm := SourceReservation.input_measure word (following raw input M clock padding word)
  exact SourceReservation.bankRuntime_le _ _ _ _ _ _ (by omega)

def polynomial : Polynomial := Polynomial.add ParsedStepCapacity.rawPolynomial
  (Polynomial.compose SourceReservation.bankPolynomial ParsedStepCapacity.outputPolynomial)
theorem polynomial_eval (size : Nat) : polynomial.eval size=ParsedStepCapacity.rawPolynomial.eval size+
    SourceReservation.bankPolynomial.eval (ParsedStepCapacity.outputPolynomial.eval size) := by
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤polynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (output raw input M clock padding (ParsedRowSource.bits M input clock)) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedStepCapacity.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail raw input (ParsedRowSource.bits M input clock) M clock padding
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedStepCapacity.rawMachine machine _ _ _ a b .accept ht hv
  have hs := runtime_le raw input M clock padding (ParsedStepCapacity.outputPolynomial.eval raw.length) (ParsedRowSource.bits M input clock)
    (ParsedStepCapacity.parsed_output_size raw input M clock padding hp hframe)
  exact ⟨padding,hgap,hframe,k,by rw [polynomial_eval]; omega,actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤polynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedStepCapacity.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedStepCapacity.rawMachine machine _ _ a ht
  exact ⟨k,by rw [polynomial_eval]; omega,hr⟩

theorem polynomial_time : polyTime rawMachine := by
  refine ⟨polynomial,?_⟩
  intro raw
  have hrun : ∃ k, k≤polynomial.eval raw.length ∧ (steps rawMachine (initConfig rawMachine raw) k).IsHalted := by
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
  change (steps rawMachine (initConfig rawMachine raw) (polynomial.eval raw.length)).IsHalted
  rw [show polynomial.eval raw.length=k+(polynomial.eval raw.length-k) by omega,steps_add,steps_of_halted hh]
  exact hh

theorem parsed_output_size (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (fields raw input M clock padding (ParsedRowSource.bits M input clock))+
      (fields raw input M clock padding (ParsedRowSource.bits M input clock)).length≤ParsedStepCapacity.outputPolynomial.eval raw.length := by
  rw [output_measure]
  exact ParsedStepCapacity.parsed_output_size raw input M clock padding hp hframe

end PNP.Intuitionistic.SATArithmetic.ParsedStepReservation
