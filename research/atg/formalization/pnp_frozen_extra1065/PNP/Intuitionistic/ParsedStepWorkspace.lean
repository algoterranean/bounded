import PNP.Intuitionistic.ParsedRowSource
import PNP.Intuitionistic.StepWorkspacePrepare

/-! Raw instances now reach the persistent transition-workspace layout.
The source word, context, clock and variable count are physically retained.
The capacity placeholder must still be filled before the step loop runs. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepWorkspace

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput
open MarkedFieldOutput

abbrev bank (raw input : BitString) (M : EffNTM n) (clock padding : Nat) := ParsedRowSource.fields raw input M clock padding
def variables (_M : EffNTM n) (input : BitString) (clock : Nat) := TableauHistory.variables n (WindowHistory.width input clock) clock
def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  StepWorkspacePrepare.prepared (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word
def machine : TM 3420 := seq ParsedRowSource.rewind StepWorkspacePrepare.machine
def rawMachine : TM 8963 := seq ParsedRowSource.rawMachine machine
def runtime (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  volume (bank raw input M clock padding)+46+
    StepWorkspacePrepare.runtime (bank raw input M clock padding) (variables M input clock)
      (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word.length word

theorem zero_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[16]?=some [] := rfl
theorem row_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[18]?=some (List.replicate (ParsedFinalSource.rowWidth M input clock) .one) := rfl
theorem states_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[8]?=some (List.replicate n .one) := rfl
theorem width_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[4]?=some (List.replicate (WindowHistory.width input clock) .one) := rfl
theorem clock_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[19]?=some (List.replicate clock .one) := rfl

theorem source_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word)[35]?=some (word.map bitToSymbol) := by
  have h := StepWorkspacePrepare.source_field (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word
  rw [ParsedRowSource.fields_length] at h
  exact h
theorem capacity_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word)[36]?=some [] := by
  have h := StepWorkspacePrepare.tail_field (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word 0
  rw [ParsedRowSource.fields_length] at h
  exact h
theorem action_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word)[37]?=some [] := by
  have h := StepWorkspacePrepare.tail_field (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word 1
  rw [ParsedRowSource.fields_length] at h
  exact h
theorem saved_clock_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word)[38]?=some (List.replicate clock .one) := by
  have h := StepWorkspacePrepare.tail_field (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word 2
  rw [ParsedRowSource.fields_length] at h
  exact h
theorem saved_variables_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word)[39]?=some (List.replicate (variables M input clock) .one) := by
  have h := StepWorkspacePrepare.tail_field (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word 3
  rw [ParsedRowSource.fields_length] at h
  exact h

theorem fields_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word).length=40 := by rw [fields,StepWorkspacePrepare.prepared_length,ParsedRowSource.fields_length]
theorem fields_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    FixedFrameScan.Clean (fields raw input M clock padding word) :=
  StepWorkspacePrepare.prepared_clean _ _ _ _ _ _ _ (ParsedRowSource.fields_clean raw input M clock padding)
theorem fields_volume (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    volume (fields raw input M clock padding word)=volume (bank raw input M clock padding)+2*variables M input clock+
      ParsedFinalSource.rowWidth M input clock+n+WindowHistory.width input clock+clock+word.length :=
  StepWorkspacePrepare.prepared_volume ..

theorem run_blank_tail (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤runtime raw input M clock padding word ∧ ∃ actual,
      steps machine ⟨.running machine.start,ParsedRowSource.output raw input M clock padding word⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (fields raw input M clock padding word) (RemoteAdd.suffix 0 [] 0 []) []) := by
  obtain ⟨a,ha,ht⟩ := ParsedRowSource.rewind_run raw input word M clock padding (variables M input clock) 0 []
  obtain ⟨b,hb,actual,hu,he⟩ := StepWorkspacePrepare.run_blank_tail (bank raw input M clock padding)
    (variables M input clock) (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock word []
    (ParsedRowSource.fields_length ..) (ParsedRowSource.fields_clean raw input M clock padding)
    (zero_field ..) (row_field ..) (states_field ..) (width_field ..) (clock_field ..)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedRowSource.rewind StepWorkspacePrepare.machine _ _ _ a b .accept ht hu
  have hv := ParsedRowSource.fields_volume raw input M clock padding
  exact ⟨k,by simp only [runtime,bank] at *; omega,actual,hr,he⟩

def polynomial : Polynomial := Polynomial.add [46,1] StepWorkspacePrepare.polynomial

theorem runtime_le (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat) (word : BitString)
    (h : volume (bank raw input M clock padding)+40+2*variables M input clock+ParsedFinalSource.rowWidth M input clock+
      n+WindowHistory.width input clock+clock+word.length≤limit) :
    runtime raw input M clock padding word≤polynomial.eval limit := by
  have hp := StepWorkspacePrepare.runtime_le (bank raw input M clock padding) (variables M input clock)
    (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock limit word
    (ParsedRowSource.fields_length ..) (zero_field ..) (row_field ..) (states_field ..) (width_field ..) (clock_field ..) h
  simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval]; omega

def expansion : Polynomial := Polynomial.compose [40,2] ParsedRowSource.outputPolynomial
def rawPolynomial : Polynomial := Polynomial.add ParsedRowSource.rawPolynomial (Polynomial.compose polynomial expansion)

theorem expansion_eval (size : Nat) : expansion.eval size=40+2*ParsedRowSource.outputPolynomial.eval size := by
  have he (x : Nat) : Polynomial.eval [40,2] x=40+2*x := by simp [Polynomial.eval,Nat.mul_comm]
  exact (Polynomial.eval_compose _ _ _).trans (he _)
theorem rawPolynomial_eval (size : Nat) : rawPolynomial.eval size=
    ParsedRowSource.rawPolynomial.eval size+polynomial.eval (expansion.eval size) := by
  rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem bank_parameters (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    ParsedFinalSource.rowWidth M input clock+n+WindowHistory.width input clock+clock≤volume (bank raw input M clock padding) := by
  simp only [bank,ParsedRowSource.fields_volume,ParsedRowSource.bank,ParsedFinalSource.fields_volume]
  omega

theorem parsed_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (bank raw input M clock padding)+40+2*variables M input clock+ParsedFinalSource.rowWidth M input clock+
      n+WindowHistory.width input clock+clock+(ParsedRowSource.bits M input clock).length≤expansion.eval raw.length := by
  have hs := ParsedRowSource.parsed_output_size raw input M clock padding hp hframe
  have hb := bank_parameters raw input M clock padding
  change volume (bank raw input M clock padding)+26+variables M input clock+_≤_ at hs
  rw [expansion_eval]
  omega

theorem parsed_output_size (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (fields raw input M clock padding (ParsedRowSource.bits M input clock))+40≤expansion.eval raw.length := by
  have h := parsed_measure raw input M clock padding hp hframe
  rw [fields_volume]
  omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (fields raw input M clock padding (ParsedRowSource.bits M input clock)) (RemoteAdd.suffix 0 [] 0 []) []) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedRowSource.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail raw input (ParsedRowSource.bits M input clock) M clock padding
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedRowSource.rawMachine machine _ _ _ a b .accept ht hv
  have hbBound := runtime_le raw input M clock padding (expansion.eval raw.length) (ParsedRowSource.bits M input clock)
    (parsed_measure raw input M clock padding hp hframe)
  exact ⟨padding,hgap,hframe,k,by rw [rawPolynomial_eval]; omega,actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedRowSource.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedRowSource.rawMachine machine _ _ a ht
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

end PNP.Intuitionistic.SATArithmetic.ParsedStepWorkspace
