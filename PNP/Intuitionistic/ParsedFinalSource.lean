import PNP.Intuitionistic.InitialPinBank
import PNP.Intuitionistic.FinalSourcePrepare

/-! Append final acceptance after the initial pin, starting with the actual
raw-instance computation. All retained fields and source bits are accounted
for; the raw machine is fixed independently of the encoded machine and clock. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedFinalSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput PNP.Problems
open MarkedFieldOutput

abbrev bank (raw input : BitString) (M : EffNTM n) (clock padding : Nat) := InitialPinBank.fields raw input M clock padding
def rowWidth (_M : EffNTM n) (input : BitString) (clock : Nat) := TableauHistory.rowWidth n (WindowHistory.width input clock)
def finalIndex (_M : EffNTM n) (input : BitString) (clock : Nat) := FinalConstraintSource.index n (WindowHistory.width input clock) clock
def tail : TM 631 := seq FinalSourcePrepare.machine FinalConstraintSource.indexed
def machine : TM 668 := seq InitialPinBank.machine tail
def rawMachine : TM 3304 := seq ParsedInitialPin.rawMachine machine

def frame (raw input : BitString) (M : EffNTM n) (clock padding : Nat) : List Symbol :=
  RemoteUnaryAppend.innerFrame (rowWidth M input clock) (RemoteUnaryAppend.innerFrame clock
    (MarkedFieldOutput.frame (FinalSourcePrepare.saved (bank raw input M clock padding) (rowWidth M input clock)) []))
def bits (M : EffNTM n) (input : BitString) (clock : Nat) : BitString :=
  InitialPinSource.bits M input clock++FinalConstraintSource.bits (finalIndex M input clock)
def runtime (raw input : BitString) (M : EffNTM n) (clock padding written : Nat) : Nat :=
  volume (bank raw input M clock padding)+37+
  FinalSourcePrepare.runtime (bank raw input M clock padding) (rowWidth M input clock) clock n written+
  FinalConstraintSource.indexedRuntime n (WindowHistory.width input clock) clock written

def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) : List (List Symbol) :=
  FinalSourcePrepare.prepared (bank raw input M clock padding) (rowWidth M input clock) clock

theorem fields_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (fields raw input M clock padding).length=21 := by
  rw [fields,FinalSourcePrepare.prepared_length,InitialPinBank.length]
theorem fields_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    FixedFrameScan.Clean (fields raw input M clock padding) :=
  FinalSourcePrepare.prepared_clean _ _ _ (InitialPinBank.clean raw input M clock padding)
theorem fields_volume (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    volume (fields raw input M clock padding)=volume (bank raw input M clock padding)+2*rowWidth M input clock+clock := by
  rw [fields,FinalSourcePrepare.prepared_volume]
  omega
theorem fields_frame (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    MarkedFieldOutput.frame (fields raw input M clock padding) []=frame raw input M clock padding :=
  FinalSourcePrepare.prepared_frame _ _ _ _

def rewind : TM 43 := MarkedFieldOutput.backward 21

theorem rewind_run (raw input word : BitString) (M : EffNTM n) (clock padding index capacity : Nat) (right : List Symbol) :
    ∃ k, k≤volume (fields raw input M clock padding)+43 ∧
      steps rewind ⟨.running rewind.start,layout index word capacity (frame raw input M clock padding) right⟩ k=
        ⟨.halted .accept,tape (fields raw input M clock padding) (RemoteAdd.suffix index word capacity right) []⟩ := by
  obtain ⟨k,hk,ht⟩ := backward_run (fields raw input M clock padding) (RemoteAdd.suffix index word capacity right) []
    (fields_clean raw input M clock padding)
  rw [fields_length] at hk ht
  rw [fields_frame] at ht
  exact ⟨k,by omega,ht⟩

theorem clock_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[3]?=some (List.replicate clock .one) := rfl
theorem states_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[8]?=some (List.replicate n .one) := rfl

theorem run_blank_tail (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤runtime raw input M clock padding word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        layout (rowWidth M input clock) word 0 (ParsedInitialPin.finalFrame raw input M clock padding) []⟩ k=
          ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
            (layout (finalIndex M input clock) (word++FinalConstraintSource.bits (finalIndex M input clock)) 0
              (frame raw input M clock padding) []) := by
  obtain ⟨a,ha,ht⟩ := InitialPinBank.run raw input word M clock padding (rowWidth M input clock) 0 []
  obtain ⟨b,hb,middleTape,hu,he⟩ := FinalSourcePrepare.run_blank_tail (bank raw input M clock padding)
    (rowWidth M input clock) clock n word [] (InitialPinBank.length ..) (InitialPinBank.clean raw input M clock padding)
    (clock_field ..) (states_field ..)
  obtain ⟨c,hc,out,hv,he'⟩ := FinalConstraintSource.indexed_run_blank_tail n (WindowHistory.width input clock) clock word
    (MarkedFieldOutput.frame (FinalSourcePrepare.saved (bank raw input M clock padding) (rowWidth M input clock)) [])
  obtain ⟨actual,hw,he''⟩ := run_of_tapeEquiv FinalConstraintSource.indexed he hv
  obtain ⟨d,hd,hx⟩ := seq_bounded_runs FinalSourcePrepare.machine FinalConstraintSource.indexed _ _ _ b c .accept hu hw
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs InitialPinBank.machine tail _ _ _ a d .accept ht hx
  exact ⟨k,by simp only [runtime,bank] at *; omega,actual,hr,he''.trans he'⟩

theorem source_eq (M : EffNTM n) (input : BitString) (clock : Nat) (rest : LocalConstraints.System) :
    bits M input clock++SystemWriter.source rest=
      SystemWriter.source (TableauHistory.pin 0 (WindowHistory.width input clock) (WindowHistory.initial M input clock)::
        TableauHistory.finish (TableauHistory.base n (WindowHistory.width input clock) clock) n::rest) := by
  rw [bits,List.append_assoc]
  rw [show finalIndex M input clock=FinalConstraintSource.index n (WindowHistory.width input clock) clock from rfl,
    FinalConstraintSource.indexed_source,InitialPinSource.source_eq]

def polynomial : Polynomial := Polynomial.add [37,1]
  (Polynomial.add FinalSourcePrepare.polynomial FinalConstraintSource.indexedPolynomial)

theorem runtime_le (raw input : BitString) (M : EffNTM n) (clock padding written limit : Nat)
    (h : volume (bank raw input M clock padding)+18+rowWidth M input clock+clock+n+written≤limit) :
    runtime raw input M clock padding written≤polynomial.eval limit := by
  have hp := (FinalSourcePrepare.bounds (bank raw input M clock padding) (rowWidth M input clock) clock n written limit
    (InitialPinBank.length ..) (clock_field ..) (states_field ..) h).1
  have hf := FinalConstraintSource.indexedRuntime_le n (WindowHistory.width input clock) clock written limit
    (by simp only [rowWidth,TableauHistory.rowWidth] at h; omega)
  simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  omega

def expansion : Polynomial := Polynomial.add ParsedInitialPin.entryPolynomial
  (Polynomial.compose (Polynomial.add [75,30] InitialPinSource.sizePolynomial) ParsedInitialPin.parameterPolynomial)
def rawPolynomial : Polynomial := Polynomial.add ParsedInitialPin.rawPolynomial (Polynomial.compose polynomial expansion)

theorem parsed_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (bank raw input M clock padding)+18+rowWidth M input clock+clock+n+(InitialPinSource.bits M input clock).length≤
      expansion.eval raw.length := by
  have hi := (ParsedInitialPin.parsed_parameters raw input clock M hp).2
  have hs := ParsedInstanceFields.parsed_span raw input clock ⟨n,M⟩ hp
  rw [ParsedInstanceFields.output_span] at hs
  have hv := InitialPinSource.values_length_le M input clock (ParsedInitialPin.parameterPolynomial.eval raw.length) hi
  simp only [InitialPinSource.values,PinnedRowSource.values_length,InitialPinSource.dimensionPolynomial,
    Polynomial.eval] at hv
  have hb := InitialPinSource.bits_length_le M input clock (ParsedInitialPin.parameterPolynomial.eval raw.length) hi
  have hn := M.start.isLt
  rw [expansion,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval_add,ParsedInitialPin.entryPolynomial_eval]
  simp only [bank,InitialPinBank.volume_eq,rowWidth,Polynomial.eval]
  omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (layout (finalIndex M input clock) (bits M input clock) 0 (frame raw input M clock padding) []) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedInitialPin.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail raw input (InitialPinSource.bits M input clock) M clock padding
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedInitialPin.rawMachine machine _ _ _ a b .accept ht hv
  have hbBound := runtime_le raw input M clock padding (InitialPinSource.bits M input clock).length (expansion.eval raw.length)
    (parsed_measure raw input M clock padding hp hframe)
  exact ⟨padding,hgap,hframe,k,by rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]; omega,
    actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedInitialPin.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedInitialPin.rawMachine machine _ _ a ht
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

end PNP.Intuitionistic.SATArithmetic.ParsedFinalSource
