import PNP.Complexity.InstanceSyntax
import PNP.TM.MarkedFieldOutput

/-! Convert the exact instance parser's successful output into marked input,
length and clock fields followed by a zero accumulator and empty output.
The length register uses the parser's existing blank gap. All older validation
frames survive. The raw composition still rejects malformed instances; its
eventual accepting clean fallback is a separate reduction obligation. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedInstanceFields

open PNP.Strings PNP.TM PNP.Complexity PNP.TM.SegmentScan PNP.TM.FramedOutput

def fields (input : BitString) (clock : Nat) : List (List Symbol) :=
  [input.map bitToSymbol, List.replicate input.length .one, List.replicate clock .one]

def outputTape (input : BitString) (clock : Nat) (older : List Symbol) : Tape :=
  MarkedFieldOutput.tape (fields input clock) (RemoteAdd.suffix 0 [] 0 []) older

def scan : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .blank => ⟨.running 1, .mark, .right⟩
    | 1, .blank => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .right⟩
    | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .mark => ⟨.running 3, .mark, .right⟩
    | 3, .blank => ⟨.halted .accept, .mark, .left⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def machine : TM 11 := seq scan (MarkedFieldOutput.backward 3)
def runtime (length clock : Nat) : Nat := 4*length+2*clock+11

theorem fields_clean (input : BitString) (clock : Nat) :
    FixedFrameScan.Clean (fields input clock) := by
  intro field hf s hs
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    cases b <;> decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    decide

theorem fields_volume (input : BitString) (clock : Nat) :
    MarkedFieldOutput.volume (fields input clock) = 2*input.length+clock := by
  simp only [fields, MarkedFieldOutput.volume, List.map_cons, List.map_nil,
    List.length_map, List.length_replicate, List.sum_cons, List.sum_nil]
  omega

theorem scan_run (input : BitString) (clock : Nat) (older : List Symbol) :
    steps scan ⟨.running scan.start, SavedInputReturn.outputTape input clock older⟩
      (2*input.length+clock+4) =
        ⟨.halted .accept, FramedSourceLoop.marked (RemoteAdd.suffix 0 [] 0 [])
          (MarkedFieldOutput.frame (fields input clock) older)⟩ := by
  let bits := input.map bitToSymbol
  let ones := List.replicate input.length Symbol.one
  let count := List.replicate clock Symbol.one
  let saved := bits.reverse ++ .mark :: older
  have h0 := scan_bits_right scan 0 input (.mark :: older)
    (.blank :: (List.replicate input.length .blank ++ .mark :: (count ++ [.mark,.blank])))
    (by intro b; cases b <;> rfl)
  have h1 := step_right scan 0 .blank .mark (.running 1) saved
    (List.replicate input.length .blank ++ .mark :: (count ++ [.mark,.blank])) rfl
  have h2 := scan_right scan 1 (fun _ => .one) (List.replicate input.length .blank)
    (.mark :: saved) (.mark :: (count ++ [.mark,.blank])) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate,List.map_replicate,List.reverse_replicate] at h2
  have h3 := step_right scan 1 .mark .mark (.running 2) (ones ++ .mark :: saved)
    (count ++ [.mark,.blank]) rfl
  have h4 := scan_right scan 2 id count (.mark :: (ones ++ .mark :: saved)) [.mark,.blank] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [count,List.length_replicate,List.map_id,List.reverse_replicate] at h4
  have h5 : steps scan ⟨.running 2,fromRight (count ++ .mark :: (ones ++ .mark :: saved)) [.mark,.blank]⟩ 2 =
      ⟨.halted .accept,fromRight (count ++ .mark :: (ones ++ .mark :: saved)) [.mark,.mark]⟩ := rfl
  have ht := chain (chain (chain (chain (chain h0 (k:=1) h1) h2) (k:=1) h3) h4) h5
  have he : input.length+1+input.length+1+clock+2=2*input.length+clock+4 := by omega
  simpa only [he,SavedInputReturn.outputTape,scan,fields,MarkedFieldOutput.frame,
    RemoteAdd.suffix,FramedSourceLoop.marked,List.replicate_zero,List.map_nil,
    List.nil_append,List.append_nil,List.reverse_replicate,bits,ones,count,saved] using ht

theorem run (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ k, k≤runtime input.length clock ∧
      steps machine ⟨.running machine.start,SavedInputReturn.outputTape input clock older⟩ k =
        ⟨.halted .accept,outputTape input clock older⟩ := by
  obtain ⟨b,hb,ht⟩ := MarkedFieldOutput.backward_run (fields input clock)
    (RemoteAdd.suffix 0 [] 0 []) older (fields_clean input clock)
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs scan (MarkedFieldOutput.backward 3) _ _ _
    (2*input.length+clock+4) b .accept (scan_run input clock older) ht
  rw [fields_volume] at hb
  change b≤2*input.length+clock+2*3+1 at hb
  exact ⟨k,by unfold runtime; omega,hr⟩

theorem output_span (input : BitString) (clock : Nat) (older : List Symbol) :
    tapeSpan (outputTape input clock older)=2*input.length+clock+older.length+5 := by
  simp only [outputTape,MarkedFieldOutput.tape,fields,MarkedFieldOutput.data,
    RemoteAdd.suffix,FramedSourceLoop.marked,fromRight,List.replicate_zero,List.map_nil,
    List.nil_append,List.append_nil,tapeSpan,List.length_append,List.length_cons,
    List.length_nil,List.length_map,List.length_replicate]
  omega

def rawMachine : TM 844 := seq InstanceSyntax.machine machine
def polynomial : Polynomial := Polynomial.add InstanceSyntax.timePolynomial [11,4]

theorem parsed_size (raw input : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((M,input,clock),[])) :
    input.length+clock≤raw.length := by
  obtain ⟨n,M⟩ := M
  have h := UniversalBoundedNP.instanceCode.parsed_length hp
  rw [UniversalBoundedNP.instance_encode_length] at h
  simp only [List.length_nil] at h
  omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((M,input,clock),[])) :
    ∃ k, k≤polynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k =
        ⟨.halted .accept,outputTape input clock
          (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw))⟩ := by
  obtain ⟨a,ha,ht,_⟩ := InstanceSyntax.parsed_run raw input clock M hp
  obtain ⟨b,hb,hu⟩ := run input clock (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw))
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs InstanceSyntax.machine machine _ _ _ a b .accept ht hu
  have hs := parsed_size raw input clock M hp
  refine ⟨k,?_,hr⟩
  simp only [polynomial,Polynomial.eval_add,Polynomial.eval]
  unfold runtime at hb
  omega

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤polynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k =
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := InstanceSyntax.polynomial_run raw
  simp only [hp,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at ht
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject InstanceSyntax.machine machine _ _ a ht
  exact ⟨k,by simp only [polynomial,Polynomial.eval_add]; omega,hr⟩

def resultTape (raw : BitString) : Tape :=
  match InstanceSyntax.parse raw with
  | none => InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)
  | some (_,input,clock) => outputTape input clock
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw))

theorem raw_run (raw : BitString) :
    ∃ k, k≤polynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k =
        ⟨.halted (if (InstanceSyntax.parse raw).isSome then .accept else .reject),resultTape raw⟩ := by
  cases hp : InstanceSyntax.parse raw with
  | none => simpa only [hp,resultTape] using raw_reject_run raw hp
  | some value =>
      obtain ⟨M,input,clock⟩ := value
      simpa only [hp,resultTape] using raw_parsed_run raw input clock M
        ((InstanceSyntax.parse_spec raw (M,input,clock)).mp hp)

theorem polynomial_time : polyTime rawMachine := by
  refine ⟨polynomial,?_⟩
  intro raw
  obtain ⟨k,hk,ht⟩ := raw_run raw
  have hh : (steps rawMachine (initConfig rawMachine raw) k).IsHalted := by
    rw [ht]; exact ⟨_,rfl⟩
  change (steps rawMachine (initConfig rawMachine raw) (polynomial.eval raw.length)).IsHalted
  rw [show polynomial.eval raw.length=k+(polynomial.eval raw.length-k) by omega,
    steps_add,steps_of_halted hh]
  exact hh

theorem parsed_span (raw input : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((M,input,clock),[])) :
    tapeSpan (outputTape input clock (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)))
      ≤64*(raw.length+5)*(raw.length+5)+1 := by
  obtain ⟨⟨M',rest⟩,hm,_⟩ := Option.bind_eq_some_iff.mp hp
  have hs := InstanceSyntax.raw_result_span raw rest M' hm
  rw [InstanceSyntax.result_success raw input clock M _ hp,SavedInputReturn.output_span] at hs
  rwa [output_span]

end PNP.Intuitionistic.SATArithmetic.ParsedInstanceFields
