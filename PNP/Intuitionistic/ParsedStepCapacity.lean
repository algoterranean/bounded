import PNP.Intuitionistic.ParsedStepMeasure
import PNP.TM.MarkedPolynomial

/-! Compute the proved step-loop reservation as an actual unary accumulator.
The original forty fields, saved footprint and polynomial intermediates remain
on tape. Moving this capacity into the placeholder beside the source, followed
by erasure and step-loop entry, is still a separate adapter obligation. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepCapacity

open PNP.Strings PNP.TM PNP.Complexity Tape MarkedFieldOutput FixedFrameScan

abbrev reservation := TableauStepLoop.workspacePolynomial
def withSavedArgument (M : TM count) : TM (171+count) := seq (MarkedFieldCopy.save 40) M
def withRawPrefix (M : TM count) : TM (20926+count) := seq ParsedStepMeasure.rawMachine M
def evaluate : TM (MarkedPolynomial.compactSize 41 reservation) :=
  MarkedPolynomial.compiled (40 : Fin 41) reservation
def machine : TM (171+MarkedPolynomial.compactSize 41 reservation) :=
  withSavedArgument evaluate
def rawMachine : TM (20926+(171+MarkedPolynomial.compactSize 41 reservation)) :=
  withRawPrefix machine
def bank (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  ParsedStepWorkspace.fields raw input M clock padding word++
    [List.replicate (ParsedStepBudget.footprint raw input M clock padding word) .one]
def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  MarkedPolynomial.fields reservation (bank raw input M clock padding word)
    (ParsedStepBudget.footprint raw input M clock padding word)
def output (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  tape (fields raw input M clock padding word)
    (RemoteAdd.suffix (ParsedStepBudget.capacity raw input M clock padding word) [] 0 []) []
def runtime (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  MarkedFieldCopy.saveRuntime (ParsedStepWorkspace.fields raw input M clock padding word)
    (ParsedStepBudget.footprint raw input M clock padding word) 0+
    MarkedPolynomial.runtime reservation (bank raw input M clock padding word) 40
      (ParsedStepBudget.footprint raw input M clock padding word) 0

theorem bank_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (bank raw input M clock padding word).length=41 := by simp only [bank,List.length_append,
      List.length_cons,List.length_nil,ParsedStepWorkspace.fields_length]
theorem bank_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    Clean (bank raw input M clock padding word) := clean_append
      (ParsedStepWorkspace.fields_clean raw input M clock padding word) (unary_clean [_])
theorem bank_argument (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (bank raw input M clock padding word)[40]?=
      some (List.replicate (ParsedStepBudget.footprint raw input M clock padding word) .one) := by
  rw [bank,←ParsedStepWorkspace.fields_length raw input M clock padding word]
  simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
theorem bank_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    volume (bank raw input M clock padding word)+41=2*ParsedStepBudget.footprint raw input M clock padding word+1 := by
  simp only [bank,volume_append,volume_cons,List.length_replicate,show volume []=0 from rfl,
    Nat.add_zero,ParsedStepBudget.footprint]; omega

theorem run_blank_tail (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤runtime raw input M clock padding word ∧ ∃ actual,
      steps machine ⟨.running machine.start,ParsedStepMeasure.output raw input M clock padding word⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (output raw input M clock padding word) := by
  let original := ParsedStepWorkspace.fields raw input M clock padding word
  let argument := ParsedStepBudget.footprint raw input M clock padding word
  obtain ⟨a,ha,ht⟩ := MarkedFieldCopy.save_run original argument [] 0 [] []
    (ParsedStepWorkspace.fields_clean raw input M clock padding word)
  obtain ⟨middleTape,hu,he⟩ := run_of_tapeEquiv (MarkedFieldCopy.save original.length)
    (MarkedFieldAccess.tape_blank_tail original argument [] 2 []).symm ht
  have hbank := he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)
  obtain ⟨b,hb,out,hv,he'⟩ := MarkedPolynomial.compiled_run_blank_tail reservation (bank raw input M clock padding word)
    (40 : Fin 41) argument [] [] (bank_length ..) (bank_clean raw input M clock padding word) (bank_argument ..)
  obtain ⟨actual,hw,he''⟩ := run_of_tapeEquiv evaluate hbank hv
  have hlen : original.length=40 := ParsedStepWorkspace.fields_length ..
  rw [hlen] at hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldCopy.save 40) evaluate _ _ _ a b .accept hu hw
  dsimp only [original,argument,List.length_nil] at ha hb
  change b≤MarkedPolynomial.runtime reservation (bank raw input M clock padding word) 40
    (ParsedStepBudget.footprint raw input M clock padding word) 0 at hb
  exact ⟨k,by simp only [runtime]; omega,actual,hr,he''.trans he'⟩

def polynomial : Polynomial := Polynomial.add [8,6]
  (Polynomial.compose (MarkedPolynomial.polynomial reservation) [1,2])
def rawPolynomial : Polynomial := Polynomial.add ParsedStepMeasure.polynomial
  (Polynomial.compose polynomial ParsedStepWorkspace.expansion)

theorem polynomial_eval (size : Nat) : polynomial.eval size=8+6*size+
    (MarkedPolynomial.polynomial reservation).eval (2*size+1) := by
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_compose]
  have he (x : Nat) : Polynomial.eval [1,2] x=2*x+1 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
  rw [he]
  have he' (x : Nat) : Polynomial.eval [8,6] x=8+6*x := by simp [Polynomial.eval,Nat.mul_comm]
  rw [he']
theorem rawPolynomial_eval (size : Nat) : rawPolynomial.eval size=ParsedStepMeasure.polynomial.eval size+
    polynomial.eval (ParsedStepWorkspace.expansion.eval size) := by
  rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem runtime_le (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat) (word : BitString)
    (h : ParsedStepBudget.footprint raw input M clock padding word≤limit) :
    runtime raw input M clock padding word≤polynomial.eval limit := by
  have hb := bank_measure raw input M clock padding word
  have ht := (MarkedPolynomial.bounds reservation (bank raw input M clock padding word) 40
    (ParsedStepBudget.footprint raw input M clock padding word) 0 (2*limit+1)
    (by rw [bank_length]; omega) (bank_argument ..) (by rw [bank_length]; omega)).1
  have hs : MarkedFieldCopy.saveRuntime (ParsedStepWorkspace.fields raw input M clock padding word)
      (ParsedStepBudget.footprint raw input M clock padding word) 0≤6*limit+8 := by
    simp only [MarkedFieldCopy.saveRuntime,ParsedStepWorkspace.fields_length]
    dsimp only [ParsedStepBudget.footprint] at h ⊢; omega
  rw [runtime,polynomial_eval]; omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (output raw input M clock padding (ParsedRowSource.bits M input clock)) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedStepMeasure.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail raw input (ParsedRowSource.bits M input clock) M clock padding
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedStepMeasure.rawMachine machine _ _ _ a b .accept ht hv
  have hs := runtime_le raw input M clock padding (ParsedStepWorkspace.expansion.eval raw.length) (ParsedRowSource.bits M input clock)
    (ParsedStepWorkspace.parsed_output_size raw input M clock padding hp hframe)
  exact ⟨padding,hgap,hframe,k,by rw [rawPolynomial_eval]; omega,actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedStepMeasure.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedStepMeasure.rawMachine machine _ _ a ht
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

theorem old_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString)
    (source : Fin 40) :
    (fields raw input M clock padding word)[source.val]?=
      (ParsedStepWorkspace.fields raw input M clock padding word)[source.val]? := by
  rw [fields,MarkedPolynomial.fields_old reservation _ _ source.val (by rw [bank_length]; omega),
    bank,List.getElem?_append_left (by rw [ParsedStepWorkspace.fields_length]; exact source.isLt)]

theorem fields_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    (fields raw input M clock padding word).length=41+2*reservation.length := by
  rw [fields,MarkedPolynomial.fields_length,bank_length]
theorem fields_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    Clean (fields raw input M clock padding word) :=
  MarkedPolynomial.fields_clean reservation _ _ (bank_clean raw input M clock padding word)

def outputPolynomial : Polynomial := Polynomial.compose (MarkedPolynomial.growthPolynomial reservation)
  (Polynomial.compose [1,2] ParsedStepWorkspace.expansion)
theorem parsed_output_size (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (fields raw input M clock padding (ParsedRowSource.bits M input clock))+
      (fields raw input M clock padding (ParsedRowSource.bits M input clock)).length+
      ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)≤outputPolynomial.eval raw.length := by
  have hm := bank_measure raw input M clock padding (ParsedRowSource.bits M input clock)
  have hs := ParsedStepWorkspace.parsed_output_size raw input M clock padding hp hframe
  have he (x : Nat) : Polynomial.eval [1,2] x=2*x+1 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
  exact MarkedPolynomial.output_bound reservation (Polynomial.compose [1,2] ParsedStepWorkspace.expansion)
    (bank raw input M clock padding (ParsedRowSource.bits M input clock)) 40
    (ParsedStepBudget.footprint raw input M clock padding (ParsedRowSource.bits M input clock)) raw.length
    (by rw [bank_length]; omega) (bank_argument ..) (by
      rw [bank_length,Polynomial.eval_compose,he]
      dsimp only [ParsedStepBudget.footprint] at hm
      omega)

end PNP.Intuitionistic.SATArithmetic.ParsedStepCapacity
