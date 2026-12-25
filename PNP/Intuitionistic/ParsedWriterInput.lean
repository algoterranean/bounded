import PNP.Intuitionistic.ParsedStepSource
import PNP.Intuitionistic.SourceWriterPrepare

/-! Connect the raw tableau generator to the clean CNF writer. This includes
the source terminal bit, physical copying, variable loading and erasure of
every old master/context/arithmetic field. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedWriterInput

open PNP.Strings PNP.TM PNP.Complexity Tape MarkedFieldOutput FixedFrameScan

def registers (M : EffNTM n) (input : BitString) (clock : Nat) :=
  TransitionStateLoop.registers (TableauStepLoop.position 0 n (WindowHistory.width input clock) clock)
    (TableauStepLoop.position (ParsedFinalSource.rowWidth M input clock) n (WindowHistory.width input clock) clock)
    n (WindowHistory.width input clock) 0 0
def before (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  [TransitionIndexSetup.span raw (ParsedStepEntry.gap raw input M clock padding+ParsedStepSource.growth M input clock)]++
    unary (TransitionDecodedCycle.context (registers M input clock))
def following (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  0::clock::ParsedStepEntry.retained raw input M clock padding (ParsedRowSource.bits M input clock)
def spare (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)-ParsedStepSource.consumed M input clock
def output (M : EffNTM n) (input : BitString) (clock : Nat) :=
  ConstraintWriter.inputTape (SystemWriter.source (BoundedSAT.system M input clock)) 0 (BoundedSAT.variableBound n input clock) [] 0 [] []
def machine := seq TransitionActionAdvance.enter SourceWriterPrepare.machine
def rawMachine := seq ParsedStepSource.rawMachine machine
def sizePolynomial : Polynomial := [4,2]
def polynomial : Polynomial := Polynomial.add [1] (Polynomial.compose SourceWriterPrepare.polynomial sizePolynomial)
def rawPolynomial : Polynomial := Polynomial.add ParsedStepSource.rawPolynomial
  (Polynomial.compose polynomial ParsedStepSource.outputPolynomial)

theorem before_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (before raw input M clock padding).length=8 := by
  simp only [before,List.length_append,List.length_cons,List.length_nil,unary_length,TransitionDecodedCycle.context]
theorem before_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    Clean (before raw input M clock padding) := by
  apply clean_append _ (unary_clean _)
  intro f hf; obtain rfl := List.mem_singleton.mp hf
  exact TransitionIndexSetup.span_clean _ _
theorem following_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (following raw input M clock padding).length=28 := by
  simp only [following,ParsedStepEntry.retained,List.length_cons,List.length_append,List.length_nil,
    MarkedPolynomial.intermediates_length]
  rfl
theorem base_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (following raw input M clock padding)[2]?=some (BoundedSAT.variableBound n input clock) := rfl

theorem fields_eq (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ParsedStepSource.fields raw input M clock padding=
      SourceWriterPrepare.bank (before raw input M clock padding) (ParsedStepSource.bits M input clock)
        (spare raw input M clock padding+1) (following raw input M clock padding) := by
  have hc := ParsedStepSource.consumed_le raw input M clock padding hp
  have he : ParsedStepBudget.capacity raw input M clock padding (ParsedRowSource.bits M input clock)+1-ParsedStepSource.consumed M input clock=
      spare raw input M clock padding+1 := by simp only [spare]; omega
  simp only [ParsedStepSource.fields,TableauClockBody.fields,SourceWriterPrepare.bank,before,registers,following,
    he,MarkedTailIncrement.field,PaddedBinaryCopy.span,unary,List.map_append,List.map_cons,List.map_nil,
    List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append]

theorem enter_run (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,ParsedStepSource.output raw input M clock padding⟩ 1=
      ⟨.halted .accept,tape (SourceWriterPrepare.bank (before raw input M clock padding) (ParsedStepSource.bits M input clock)
        (spare raw input M clock padding+1) (following raw input M clock padding)) (RemoteAdd.suffix 0 [] 0 []) []⟩ := by
  rw [ParsedStepSource.output_eq raw input M clock padding hp,fields_eq raw input M clock padding hp]
  have hnonempty : ∃ first later, data (SourceWriterPrepare.bank (before raw input M clock padding) (ParsedStepSource.bits M input clock)
      (spare raw input M clock padding+1) (following raw input M clock padding)) (RemoteAdd.suffix 0 [] 0 [])=first::later := by
    simp only [SourceWriterPrepare.bank,before,data_append,data]
    cases TransitionIndexSetup.span raw (ParsedStepEntry.gap raw input M clock padding+ParsedStepSource.growth M input clock) with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,he⟩ := hnonempty
  simpa only [tape,he] using TransitionActionAdvance.enter_run first later []

theorem base_le_sum (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    BoundedSAT.variableBound n input clock≤(following raw input M clock padding).sum := by
  have hb (clock base footprint : Nat) (tail : List Nat) : base≤(0::clock::base::footprint::tail).sum := by
    simp only [List.sum_cons]; omega
  exact hb clock (BoundedSAT.variableBound n input clock)
    (ParsedStepBudget.footprint raw input M clock padding (ParsedRowSource.bits M input clock))
    (MarkedPolynomial.intermediates ParsedStepCapacity.reservation
      (ParsedStepBudget.footprint raw input M clock padding (ParsedRowSource.bits M input clock)))

theorem size_bound (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (h : volume (ParsedStepSource.fields raw input M clock padding)+38≤limit) :
    volume (before raw input M clock padding)+(before raw input M clock padding).length+
      (ParsedStepSource.bits M input clock).length+spare raw input M clock padding+
      (following raw input M clock padding).sum+(following raw input M clock padding).length+
      BoundedSAT.variableBound n input clock+4≤sizePolynomial.eval limit := by
  exact SourceWriterPrepare.measure_bound_of_eq _ _ _ _ _ _ _ (before_length ..) (following_length ..)
    (base_le_sum raw input M clock padding) (fields_eq raw input M clock padding hp) h

theorem run (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (h : volume (ParsedStepSource.fields raw input M clock padding)+38≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,ParsedStepSource.output raw input M clock padding⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (output M input clock) := by
  obtain ⟨a,ha,actual,ht,he⟩ := SourceWriterPrepare.run (before raw input M clock padding)
    (ParsedStepSource.bits M input clock) (spare raw input M clock padding) (following raw input M clock padding)
    (BoundedSAT.variableBound n input clock) (before_length ..) (following_length ..)
    (before_clean raw input M clock padding) (base_field ..)
  have hb := SourceWriterPrepare.runtime_le (before raw input M clock padding) (ParsedStepSource.bits M input clock)
    (spare raw input M clock padding) (following raw input M clock padding) (BoundedSAT.variableBound n input clock)
    (sizePolynomial.eval limit) (before_length ..) (following_length ..) (base_field ..)
    (size_bound raw input M clock padding limit hp h)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter SourceWriterPrepare.machine _ _ _ 1 a .accept
    (enter_run raw input M clock padding hp) ht
  have hs : ParsedStepSource.bits M input clock++[true]=SystemWriter.source (BoundedSAT.system M input clock) := ParsedStepSource.source_eq M input clock
  rw [hs] at he
  refine ⟨k,?_,actual,hr,he⟩
  simp only [polynomial,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval,Nat.mul_zero,Nat.add_zero]
  omega

theorem writer_size_bound (raw input : BitString) (M : EffNTM n) (clock padding limit : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (h : volume (ParsedStepSource.fields raw input M clock padding)+38≤limit) :
    SystemWriter.sourceLength (BoundedSAT.system M input clock)+BoundedSAT.variableBound n input clock+2≤sizePolynomial.eval limit := by
  have hs := size_bound raw input M clock padding limit hp h
  have he := congrArg List.length (ParsedStepSource.source_eq M input clock)
  change (ParsedStepSource.bits M input clock++[true]).length=SystemWriter.sourceLength (BoundedSAT.system M input clock) at he
  simp only [List.length_append,List.length_cons,List.length_nil] at he
  omega

theorem rawPolynomial_eval (size : Nat) : rawPolynomial.eval size=ParsedStepSource.rawPolynomial.eval size+
    polynomial.eval (ParsedStepSource.outputPolynomial.eval size) := by
  rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
      steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (output M input clock) ∧
        SystemWriter.sourceLength (BoundedSAT.system M input clock)+BoundedSAT.variableBound n input clock+2≤
          sizePolynomial.eval (ParsedStepSource.outputPolynomial.eval raw.length) := by
  obtain ⟨padding,hgap,hframe,a,ha,first,ht,he⟩ := ParsedStepSource.raw_parsed_run raw input clock M hp
  have hs := ParsedStepSource.parsed_output_size raw input M clock padding hp hframe
  rw [ParsedStepSource.fields_length] at hs
  obtain ⟨b,hb,out,hu,he'⟩ := run raw input M clock padding (ParsedStepSource.outputPolynomial.eval raw.length) hp hs
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedStepSource.rawMachine machine _ _ _ a b .accept ht hv
  exact ⟨k,by rw [rawPolynomial_eval]; omega,actual,hr,he''.trans he',writer_size_bound raw input M clock padding _ hp hs⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedStepSource.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedStepSource.rawMachine machine _ _ a ht
  exact ⟨k,by rw [rawPolynomial_eval]; omega,hr⟩

end PNP.Intuitionistic.SATArithmetic.ParsedWriterInput
