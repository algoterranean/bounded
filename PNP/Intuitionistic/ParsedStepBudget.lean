import PNP.Intuitionistic.ParsedStepWorkspace
import PNP.Intuitionistic.TableauStepLoop

/-! The exact reservation to construct in the prepared transition workspace.
The forty-field footprint bounds the step-loop source parameters, so one
fixed polynomial of that footprint suffices for every adjacent step. This is
a bound on the required allocation, not a claim that it has been allocated. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedStepBudget

open PNP.Strings PNP.TM PNP.Complexity MarkedFieldOutput

def after (input : BitString) (clock : Nat) := (PrefixCode.bits.prod PrefixCode.nat).encode (input,clock)
def footprint (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  volume (ParsedStepWorkspace.fields raw input M clock padding word)+40
def capacity (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  TableauStepLoop.workspacePolynomial.eval (footprint raw input M clock padding word)

theorem parsed_master (raw input : BitString) (M : EffNTM n) (clock : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    raw=UniversalBoundedNP.encodeMachine ⟨n,M⟩++after input clock := by
  have h := UniversalBoundedNP.instanceCode.reconstruct raw (⟨n,M⟩,input,clock) [] hp
  change (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after input clock)++[]=raw at h
  simpa only [List.append_nil] using h.symm

theorem source_size_bound (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word suffix : BitString)
    (hraw : raw=UniversalBoundedNP.encodeMachine ⟨n,M⟩++suffix) :
    TableauStepLoop.sourceSize M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock suffix≤
      footprint raw input M clock padding word := by
  have hl := congrArg List.length hraw
  rw [List.length_append] at hl
  simp only [TableauStepLoop.sourceSize,TransitionHeadLoop.commonSize,TransitionStateLoop.commonSize,
    footprint,ParsedStepWorkspace.fields_volume,ParsedStepWorkspace.bank,ParsedRowSource.fields_volume,
    ParsedRowSource.bank,ParsedFinalSource.fields_volume,ParsedFinalSource.bank,InitialPinBank.volume_eq]
  omega

theorem required_le (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    TableauStepLoop.required M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock≤
      capacity raw input M clock padding word :=
  (TableauStepLoop.data_bounds M 0 (ParsedFinalSource.rowWidth M input clock) (WindowHistory.width input clock) clock
    (after input clock) (footprint raw input M clock padding word)
    (source_size_bound raw input M clock padding word (after input clock) (parsed_master raw input M clock hp))).2

def polynomial : Polynomial := Polynomial.compose TableauStepLoop.workspacePolynomial ParsedStepWorkspace.expansion

theorem capacity_raw_le (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    capacity raw input M clock padding (ParsedRowSource.bits M input clock)≤polynomial.eval raw.length := by
  have h := Polynomial.eval_mono TableauStepLoop.workspacePolynomial
    (ParsedStepWorkspace.parsed_output_size raw input M clock padding hp hframe)
  rw [polynomial,Polynomial.eval_compose]
  exact h

end PNP.Intuitionistic.SATArithmetic.ParsedStepBudget
