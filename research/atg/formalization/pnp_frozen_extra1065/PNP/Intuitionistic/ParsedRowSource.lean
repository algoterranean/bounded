import PNP.Intuitionistic.ParsedFinalSource
import PNP.Intuitionistic.RowLoopPrepare
import PNP.TM.FramedReset

/-! Generate all valid-row constraints after initial and final acceptance,
starting from raw instances. The original master and the complete retained
bank survive, and the live base becomes the exact tableau variable count. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedRowSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput PNP.Problems
open MarkedFieldOutput

def remaining (input : BitString) (clock : Nat) := WindowHistory.width input clock-1
def body : TM 2182 := seq RowLoopPrepare.machine RowSourceLoop.machine
def enter : TM 2225 := seq ParsedFinalSource.rewind body
def machine : TM 2239 := seq FramedReset.machine enter
def rawMachine : TM 5543 := seq ParsedFinalSource.rawMachine machine

abbrev bank (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  ParsedFinalSource.fields raw input M clock padding
def frame (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  RemoteUnaryAppend.innerFrame (clock+1) (ParsedFinalSource.frame raw input M clock padding)
def bits (M : EffNTM n) (input : BitString) (clock : Nat) :=
  ParsedFinalSource.bits M input clock++RowSourceLoop.bits 0 n (remaining input clock) (clock+1)
def output (raw input : BitString) (M : EffNTM n) (clock padding : Nat) (word : BitString) :=
  RowStateLoad.inputTape (n+1) (WindowHistory.width input clock) 3
    (TableauHistory.variables n (WindowHistory.width input clock) clock) word 0
    (frame raw input M clock padding) []
def runtime (raw input : BitString) (M : EffNTM n) (clock padding written : Nat) :=
  FramedReset.runtime (ParsedFinalSource.finalIndex M input clock) written+
  volume (bank raw input M clock padding)+43+
  RowLoopPrepare.runtime (bank raw input M clock padding) (clock+1) n (WindowHistory.width input clock) written+
  RowSourceLoop.runtime 0 n (remaining input clock) (clock+1) written

theorem remaining_width (input : BitString) (clock : Nat) : remaining input clock+1=WindowHistory.width input clock := by
  simp only [remaining,WindowHistory.width]; omega
theorem count_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[7]?=some (List.replicate (clock+1) .one) := rfl
theorem states_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[8]?=some (List.replicate n .one) := rfl
theorem width_field (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (bank raw input M clock padding)[4]?=some (List.replicate (WindowHistory.width input clock) .one) := rfl

def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  RowLoopPrepare.prepared (bank raw input M clock padding) (clock+1) n (WindowHistory.width input clock)
def outer (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :=
  RowLoopPrepare.counted (bank raw input M clock padding) (clock+1)
def rewind : TM 45 := MarkedFieldOutput.backward 22

theorem fields_length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (fields raw input M clock padding).length=26 := by
  have h := (RowLoopPrepare.lengths (bank raw input M clock padding) (clock+1) n (WindowHistory.width input clock)).2.2.2.2
  rw [ParsedFinalSource.fields_length] at h
  exact h
theorem fields_clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    FixedFrameScan.Clean (fields raw input M clock padding) := by
  rw [fields,RowLoopPrepare.prepared_eq]
  exact clean_append (ParsedFinalSource.fields_clean raw input M clock padding) (unary_clean _)
theorem fields_volume (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    volume (fields raw input M clock padding)=volume (bank raw input M clock padding)+clock+n+WindowHistory.width input clock+5 := by
  have h := (RowLoopPrepare.volumes (bank raw input M clock padding) (clock+1) n (WindowHistory.width input clock)).2.2.2.2
  change volume (fields raw input M clock padding)=_ at h
  omega
theorem outer_frame (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    MarkedFieldOutput.frame (outer raw input M clock padding) []=frame raw input M clock padding := by
  rw [outer,RowLoopPrepare.counted,FinalSourcePrepare.frame_snoc,ParsedFinalSource.fields_frame]
  rfl

theorem rewind_run (raw input word : BitString) (M : EffNTM n) (clock padding index capacity : Nat) (right : List Symbol) :
    ∃ k, k≤volume (bank raw input M clock padding)+clock+46 ∧
      steps rewind ⟨.running rewind.start,RowStateLoad.inputTape (n+1) (WindowHistory.width input clock) 3
        index word capacity (frame raw input M clock padding) right⟩ k=
          ⟨.halted .accept,tape (fields raw input M clock padding) (RemoteAdd.suffix index word capacity right) []⟩ := by
  have hc : FixedFrameScan.Clean (outer raw input M clock padding) :=
    clean_append (ParsedFinalSource.fields_clean raw input M clock padding) (unary_clean _)
  have hlen : (outer raw input M clock padding).length=22 := by
    simp only [outer,RowLoopPrepare.counted,List.length_append,ParsedFinalSource.fields_length,
      unary_length,List.length_cons,List.length_nil]
  obtain ⟨k,hk,ht⟩ := backward_run (outer raw input M clock padding)
    (RemoteAdd.suffix (n+1) [] 0 (RowStateLoad.data (WindowHistory.width input clock) 3 index word capacity right)) [] hc
  rw [hlen,outer_frame] at ht
  rw [hlen] at hk
  have hv : volume (outer raw input M clock padding)=volume (bank raw input M clock padding)+(clock+1) :=
    (RowLoopPrepare.volumes (bank raw input M clock padding) (clock+1) n (WindowHistory.width input clock)).1
  refine ⟨k,by omega,?_⟩
  simpa only [fields,RowLoopPrepare.prepared_eq,outer,RowLoopPrepare.counted,tape,data_append,
    unary,List.map_cons,List.map_nil,data,RowStateLoad.inputTape,RowStateLoad.data,
    FramedSourceLoop.inputTape,FramedSourceLoop.marked,SegmentScan.fromRight,
    RemoteAdd.suffix,List.map_nil,List.replicate_zero,List.nil_append] using ht

theorem run_blank_tail (raw input word : BitString) (M : EffNTM n) (clock padding : Nat) :
    ∃ k, k≤runtime raw input M clock padding word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,layout (ParsedFinalSource.finalIndex M input clock) word 0
        (ParsedFinalSource.frame raw input M clock padding) []⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (output raw input M clock padding
            (word++RowSourceLoop.bits 0 n (remaining input clock) (clock+1))) := by
  obtain ⟨a,ha,resetTape,ht,he⟩ := FramedReset.run_blank_tail (ParsedFinalSource.finalIndex M input clock) word
    (ParsedFinalSource.frame raw input M clock padding)
  obtain ⟨b,hb,hu⟩ := ParsedFinalSource.rewind_run raw input word M clock padding 0 0 []
  obtain ⟨rewound,hv,he'⟩ := run_of_tapeEquiv ParsedFinalSource.rewind he hu
  obtain ⟨c,hc,prepared,hw,he''⟩ := RowLoopPrepare.run_blank_tail (bank raw input M clock padding) (clock+1) n
    (remaining input clock) word [] (ParsedFinalSource.fields_length ..)
    (ParsedFinalSource.fields_clean raw input M clock padding) (count_field ..) (states_field ..)
    (by rw [remaining_width]; exact width_field ..)
  rw [ParsedFinalSource.fields_frame] at he''
  obtain ⟨preparedActual,hx,he3⟩ := run_of_tapeEquiv RowLoopPrepare.machine he' hw
  obtain ⟨d,hd,out,hy,he4⟩ := RowSourceLoop.rows_run n (remaining input clock) clock word
    (ParsedFinalSource.frame raw input M clock padding)
  obtain ⟨actual,hz,he5⟩ := run_of_tapeEquiv RowSourceLoop.machine (he3.trans he'') hy
  obtain ⟨e,heBound,hr⟩ := seq_bounded_runs RowLoopPrepare.machine RowSourceLoop.machine _ _ _ c d .accept hx hz
  obtain ⟨f,hf,hrr⟩ := seq_bounded_runs ParsedFinalSource.rewind body _ _ _ b e .accept hv hr
  obtain ⟨k,hk,hkrun⟩ := seq_bounded_runs FramedReset.machine enter _ _ _ a f .accept ht hrr
  rw [remaining_width] at hc he4
  exact ⟨k,by simp only [runtime,bank] at *; omega,actual,hkrun,he5.trans he4⟩

theorem source_eq (M : EffNTM n) (input : BitString) (clock : Nat) (rest : LocalConstraints.System) :
    bits M input clock++SystemWriter.source rest=
      SystemWriter.source (TableauHistory.pin 0 (WindowHistory.width input clock) (WindowHistory.initial M input clock)::
        TableauHistory.finish (TableauHistory.base n (WindowHistory.width input clock) clock) n::
        (TableauHistory.rows n (WindowHistory.width input clock) clock++rest)) := by
  rw [bits,List.append_assoc,RowSourceLoop.rows_source,remaining_width,ParsedFinalSource.source_eq]

def polynomial : Polynomial := Polynomial.add FramedReset.polynomial
  (Polynomial.add [43,1] (Polynomial.add RowLoopPrepare.polynomial RowSourceLoop.polynomial))

theorem runtime_le (raw input : BitString) (M : EffNTM n) (clock padding written limit : Nat)
    (h : volume (bank raw input M clock padding)+21+ParsedFinalSource.finalIndex M input clock+
      n+WindowHistory.width input clock+clock+written+2≤limit) :
    runtime raw input M clock padding written≤polynomial.eval limit := by
  have ha := FramedReset.runtime_le (ParsedFinalSource.finalIndex M input clock) written limit (by omega)
  have hb := (RowLoopPrepare.bounds (bank raw input M clock padding) (clock+1) n (WindowHistory.width input clock) written limit
    (ParsedFinalSource.fields_length ..) (count_field ..) (states_field ..) (width_field ..) (by omega)).1
  have hc := RowSourceLoop.runtime_le 0 n (remaining input clock) (clock+1) written limit
    (by have hw := remaining_width input clock; omega)
  simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  omega

def expansion : Polynomial := Polynomial.compose [20,8,2] ParsedFinalSource.expansion
def rawPolynomial : Polynomial := Polynomial.add ParsedFinalSource.rawPolynomial (Polynomial.compose polynomial expansion)

/-- Evaluate composition without expanding its coefficient list. -/
theorem rawPolynomial_eval (size : Nat) : rawPolynomial.eval size=
    ParsedFinalSource.rawPolynomial.eval size+polynomial.eval (expansion.eval size) := by
  rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem parsed_measure (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (bank raw input M clock padding)+21+ParsedFinalSource.finalIndex M input clock+
      n+WindowHistory.width input clock+clock+(ParsedFinalSource.bits M input clock).length+2≤expansion.eval raw.length := by
  have h := ParsedFinalSource.parsed_measure raw input M clock padding hp hframe
  have hc : clock≤ParsedFinalSource.expansion.eval raw.length := by omega
  have hr : ParsedFinalSource.rowWidth M input clock≤ParsedFinalSource.expansion.eval raw.length := by omega
  have hm := Nat.mul_le_mul hc hr
  have hw : WindowHistory.width input clock≤ParsedFinalSource.rowWidth M input clock := by
    simp only [ParsedFinalSource.rowWidth,TableauHistory.rowWidth]; omega
  simp only [bank,ParsedFinalSource.fields_volume,ParsedFinalSource.bits,List.length_append,FinalConstraintSource.bits_length,
    ParsedFinalSource.finalIndex,FinalConstraintSource.index,ParsedFinalSource.rowWidth,
    expansion,Polynomial.eval_compose,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,←Nat.mul_assoc] at *
  omega

def outputPolynomial : Polynomial := Polynomial.add (Polynomial.compose [31,1] expansion)
  (Polynomial.compose RowSourceLoop.sizePolynomial expansion)

theorem outputPolynomial_eval (size : Nat) : outputPolynomial.eval size=
    31+expansion.eval size+RowSourceLoop.sizePolynomial.eval (expansion.eval size) := by
  calc
    _ = (Polynomial.compose [31,1] expansion).eval size+
        (Polynomial.compose RowSourceLoop.sizePolynomial expansion).eval size := Polynomial.eval_add _ _ _
    _ = Polynomial.eval [31,1] (expansion.eval size)+
        RowSourceLoop.sizePolynomial.eval (expansion.eval size) :=
      congr (congrArg Nat.add (Polynomial.eval_compose [31,1] expansion size))
        (Polynomial.eval_compose RowSourceLoop.sizePolynomial expansion size)
    _ = _ := by
      have he (value : Nat) : Polynomial.eval [31,1] value=31+value := by
        simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
      exact congrArg (fun value => value+RowSourceLoop.sizePolynomial.eval (expansion.eval size)) (he _)

theorem row_measure (states : Nat) (input : BitString) (clock written : Nat) :
    RowSourceLoop.measure 0 states (remaining input clock) (clock+1) written=
      TableauHistory.variables states (WindowHistory.width input clock) clock+states+remaining input clock+
        written+(RowSourceLoop.bits 0 states (remaining input clock) (clock+1)).length+1 := by
  simp only [RowSourceLoop.measure,RowSourceLoop.stride,remaining_width,Nat.zero_add,
    TableauHistory.variables,Nat.mul_comm]

private theorem output_bound (retained index states width clock boundary variables rows remaining bound generated : Nat)
    (h : retained+21+index+states+width+clock+boundary+2≤bound)
    (hg : variables+states+remaining+boundary+rows+1≤generated) :
    retained+clock+states+width+5+26+variables+(boundary+rows)≤31+bound+generated := by omega

theorem parsed_output_size (raw input : BitString) (M : EffNTM n) (clock padding : Nat)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[]))
    (hframe : padding+raw.length+1=(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length) :
    volume (fields raw input M clock padding)+26+
      TableauHistory.variables n (WindowHistory.width input clock) clock+(bits M input clock).length≤
        outputPolynomial.eval raw.length := by
  have h := parsed_measure raw input M clock padding hp hframe
  have hr := remaining_width input clock
  have hm := RowSourceLoop.measure_le 0 n (remaining input clock) (clock+1)
    (ParsedFinalSource.bits M input clock).length (expansion.eval raw.length) (by omega)
  rw [row_measure] at hm
  rw [outputPolynomial_eval,fields_volume,bits,List.length_append]
  exact output_bound _ _ _ _ _ _ _ _ _ _ _ h hm

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (output raw input M clock padding (bits M input clock)) := by
  obtain ⟨padding,hgap,hframe,a,ha,middleTape,ht,he⟩ := ParsedFinalSource.raw_parsed_run raw input clock M hp
  obtain ⟨b,hb,out,hu,he'⟩ := run_blank_tail raw input (ParsedFinalSource.bits M input clock) M clock padding
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedFinalSource.rawMachine machine _ _ _ a b .accept ht hv
  have hbBound := runtime_le raw input M clock padding (ParsedFinalSource.bits M input clock).length (expansion.eval raw.length)
    (parsed_measure raw input M clock padding hp hframe)
  exact ⟨padding,hgap,hframe,k,by rw [rawPolynomial,Polynomial.eval_add,Polynomial.eval_compose]; omega,
    actual,hr,he''.trans he'⟩

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedFinalSource.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedFinalSource.rawMachine machine _ _ a ht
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

end PNP.Intuitionistic.SATArithmetic.ParsedRowSource
