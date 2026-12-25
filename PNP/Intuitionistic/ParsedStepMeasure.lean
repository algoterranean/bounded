import PNP.Intuitionistic.ParsedStepBudget
import PNP.TM.MarkedFieldMeasure

/-! Raw inputs now produce the actual unary argument of the reservation
polynomial. The forty retained fields are unchanged; their footprint is in
the live accumulator. Evaluating the polynomial and inserting capacity into
the earlier placeholder remain separate physical operations. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepMeasure

open PNP.Strings PNP.TM PNP.Complexity Tape MarkedFieldOutput

def machine : TM 11963 := MarkedFieldMeasure.machine 40
def rawMachine : TM 20926 := seq ParsedStepWorkspace.rawMachine machine
def output (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  tape (ParsedStepWorkspace.fields raw input M clock padding word)
    (RemoteAdd.suffix (ParsedStepBudget.footprint raw input M clock padding word) [] 0 []) []

theorem run_blank_tail (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤MarkedFieldMeasure.polynomial.eval (ParsedStepBudget.footprint raw input M clock padding word) ∧
      ∃ actual, steps machine ⟨.running machine.start,
        tape (ParsedStepWorkspace.fields raw input M clock padding word) (RemoteAdd.suffix 0 [] 0 []) []⟩ k=
          ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (output raw input M clock padding word) := by
  let fields := ParsedStepWorkspace.fields raw input M clock padding word
  have hlen : fields.length=40 := ParsedStepWorkspace.fields_length ..
  have hm : MarkedFieldMeasure.footprint fields=ParsedStepBudget.footprint raw input M clock padding word := by
    simp only [MarkedFieldMeasure.footprint,ParsedStepBudget.footprint,hlen,fields]
  obtain ⟨k,hk,actual,ht,he⟩ := MarkedFieldMeasure.run_blank_tail fields 0 [] []
    (ParsedStepWorkspace.fields_clean raw input M clock padding word)
  have hb := MarkedFieldMeasure.runtime_le fields 0 0 (MarkedFieldMeasure.footprint fields) (by omega)
  rw [hlen] at ht
  refine ⟨k,?_,actual,ht,?_⟩
  · rw [←hm]; exact Nat.le_trans hk hb
  · simpa only [Nat.zero_add,hm] using he

def polynomial : Polynomial := Polynomial.add ParsedStepWorkspace.rawPolynomial
  (Polynomial.compose MarkedFieldMeasure.polynomial ParsedStepWorkspace.expansion)

theorem polynomial_eval (size : Nat) : polynomial.eval size=
    ParsedStepWorkspace.rawPolynomial.eval size+
      MarkedFieldMeasure.polynomial.eval (ParsedStepWorkspace.expansion.eval size) := by
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤polynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (output raw input M clock padding (ParsedRowSource.bits M input clock)) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedStepWorkspace.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail raw input (ParsedRowSource.bits M input clock) M clock padding
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedStepWorkspace.rawMachine machine _ _ _ a b .accept ht hv
  have hs := ParsedStepWorkspace.parsed_output_size raw input M clock padding hp hframe
  have hm := Polynomial.eval_mono MarkedFieldMeasure.polynomial hs
  dsimp only [ParsedStepBudget.footprint] at hb
  exact ⟨padding,hgap,hframe,k,by rw [polynomial_eval]; omega,actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤polynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedStepWorkspace.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedStepWorkspace.rawMachine machine _ _ a ht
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

theorem output_size (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :
    volume (ParsedStepWorkspace.fields raw input M clock padding word)+40+
      ParsedStepBudget.footprint raw input M clock padding word=
        2*ParsedStepBudget.footprint raw input M clock padding word := by
  simp only [ParsedStepBudget.footprint]; omega

end PNP.Intuitionistic.SATArithmetic.ParsedStepMeasure
