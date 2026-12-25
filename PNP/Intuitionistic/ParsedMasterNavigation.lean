import PNP.Intuitionistic.ParsedWindowRegisters

/-! Reach the preserved original raw instance through the parser's validated
workspace. The three-mark boundary is distinguished by the parser's proved
route invariant, not by assuming that arbitrary joined frames are safe. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedMasterNavigation

open PNP.Strings PNP.TM PNP.Complexity PNP.TM.SegmentScan PNP.TM.FramedOutput
open UniversalBoundedNP

def lead (n gap : Nat) (word : List Symbol) : List Symbol :=
  List.replicate gap .blank ++ List.replicate (12*(n+2)) .one ++ .mark :: (word ++ [.one])

theorem lead_route (n gap : Nat) (word : List Symbol) (hw : FrameRoutes.Safe word) :
    TripleMark.Route 0 (.mark :: lead n gap word) 0 := by
  obtain ⟨q,_,hg⟩ := FrameRoutes.replicate_pass .blank (by decide) gap 1 (by decide)
  have hb : TripleMark.Route q (List.replicate (12*(n+2)) .one) 0 := by
    have he : 12*(n+2)=(12*(n+2)-1)+1 := by omega
    rw [he]
    exact TripleMark.Route.replicate_pos .one (by decide) _ q
  obtain ⟨r,_,hr⟩ := hw.1 1 (by decide)
  have ht : TripleMark.Route r [.one] 0 := .clean .one (by decide) (.nil 0)
  exact .mark0 (by simpa only [lead,List.append_assoc] using
    (hg.append hb).append (.mark0 (hr.append ht)))

theorem parsed_rows_frame (n used gap : Nat) (rows : List (Row n)) (suffix : BitString)
    (word older : List Symbol) (hw : FrameRoutes.Safe word) :
    ∃ gap' word', FrameRoutes.Safe word' ∧
      (TransitionRows.parsedTape n used gap rows suffix word older).left.tail =
        lead n gap' word' ++ TripleMark.delimiter ++ OuterCounter.frame (used+rows.length) 0 older := by
  induction rows generalizing used gap word with
  | nil =>
      refine ⟨gap,word,hw,?_⟩
      cases suffix <;> simp only [TransitionRows.parsedTape,TransitionRowCounter.layout,
        GapValidatedList.resumeTape,fromRight,lead,TransitionRowNavigation.protectedFrame,
        List.tail_cons,List.length_nil,Nat.add_zero,List.append_assoc,List.map_nil,List.map_cons,
        List.nil_append,List.cons_append]
  | cons row rows ih =>
      obtain ⟨gap',word',hs,he⟩ := ih (used+1) (TransitionRows.nextGap n gap row)
        (TransitionRows.nextWord n gap row word) (TransitionRows.nextWord_safe n gap row hw)
      exact ⟨gap',word',hs,by simpa only [TransitionRows.parsedTape,List.length_cons,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using he⟩

theorem description_frame_space (raw suffix : BitString) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : parseMachine raw=some (M,suffix)) :
    ∃ count segment, 26≤segment.length ∧ TripleMark.Route 0 (.mark :: segment) 0 ∧
      InstanceSyntax.descriptionFrame raw older=segment ++ TripleMark.delimiter ++ OuterCounter.frame count 0 older := by
  obtain ⟨n,start,rest,table,body,rows,hn,hs,hstart,hc,hr⟩ :=
    MachineDescriptionCheck.parse_headers raw suffix M hp
  have hl := (PrefixCode.parseItems_spec (UniversalBoundedNP.rowCode n) n body rows suffix hr).1
  obtain ⟨gap,word,hw,he⟩ := parsed_rows_frame n 0 (start+n+2) rows suffix [] older FrameRoutes.safe_nil
  refine ⟨n,lead n gap word,?_,lead_route n gap word hw,?_⟩
  · simp only [lead,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  rw [InstanceSyntax.descriptionFrame,
    MachineDescriptionCheck.result_after_headers n start raw rest table body older hn hs hstart hc,
    TransitionRows.result_success n 0 n (start+n+2) body suffix rows [] older hr,he,hl,Nat.zero_add]

theorem description_frame (raw suffix : BitString) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : parseMachine raw=some (M,suffix)) :
    ∃ count segment, TripleMark.Route 0 (.mark :: segment) 0 ∧
      InstanceSyntax.descriptionFrame raw older=segment ++ TripleMark.delimiter ++ OuterCounter.frame count 0 older := by
  obtain ⟨count,segment,_,hr,he⟩ := description_frame_space raw suffix M older hp
  exact ⟨count,segment,hr,he⟩

def exitCounter : TM 3 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,s,.left⟩
    | 1,.zero => ⟨.running 1,s,.left⟩
    | 1,.mark => ⟨.running 2,s,.left⟩
    | 2,.zero | 2,.one => ⟨.running 2,s,.left⟩
    | 2,.mark => ⟨.halted .accept,s,.right⟩
    | _,s => ⟨.halted .reject,s,.stay⟩

def machine : TM 6 := seq (TripleMark.scanner .left) exitCounter
def outputTape (raw : BitString) (count : Nat) (segment data : List Symbol) : Tape :=
  fromRight [.mark] (raw.map bitToSymbol ++ .mark ::
    (List.replicate (count+1) .zero ++ TripleMark.delimiter ++ (.mark :: segment).reverse ++ data))

theorem counter_run (raw : BitString) (count : Nat) (tail : List Symbol) :
    steps exitCounter ⟨.running exitCounter.start,
      FramedSourceLoop.marked tail (OuterCounter.frame count 0 (InputStateBound.sourceFrame raw))⟩
      (raw.length+count+4) =
        ⟨.halted .accept,fromRight [.mark] (raw.map bitToSymbol ++ .mark ::
          (List.replicate (count+1) .zero ++ .mark :: tail))⟩ := by
  let source := InputStateBound.sourceFrame raw
  have h0 := step_left exitCounter 0 .mark .mark (.running 1)
    (OuterCounter.frame count 0 source) tail rfl
  have h1 := scan_left exitCounter 1 id (List.replicate (count+1) .zero)
    (.mark :: source) (.mark :: tail) (by
      intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate,List.map_id,List.reverse_replicate] at h1
  have h2 := step_fromLeft exitCounter 1 .mark .mark (.running 2) source
    (List.replicate (count+1) .zero ++ .mark :: tail) rfl
  have h3 := scan_bits_left exitCounter 2 raw [.mark]
    (.mark :: (List.replicate (count+1) .zero ++ .mark :: tail)) (by intro b; cases b <;> rfl)
  have h4 := step_right exitCounter 2 .mark .mark (.halted .accept) []
    (raw.map bitToSymbol ++ .mark :: (List.replicate (count+1) .zero ++ .mark :: tail)) rfl
  have h0' : steps exitCounter ⟨.running exitCounter.start,
      FramedSourceLoop.marked tail (OuterCounter.frame count 0 source)⟩ 1 =
        ⟨.running 1,fromLeft (List.replicate (count+1) .zero ++ .mark :: source) (.mark :: tail)⟩ := by
    simpa only [OuterCounter.frame,List.replicate_zero,List.append_nil,List.replicate_succ,
      List.cons_append] using h0
  have ht := chain (chain (chain (chain h0' h1) (k:=1) h2) h3) (k:=1) h4
  have he : 1+(count+1)+1+raw.length+1=raw.length+count+4 := by omega
  simpa only [he,List.append_nil] using ht

theorem run (raw : BitString) (count : Nat) (segment data : List Symbol)
    (hp : TripleMark.Route 0 (.mark :: segment) 0) :
    ∃ k, k≤segment.length+raw.length+count+8 ∧
      steps machine ⟨.running machine.start,FramedSourceLoop.marked data
        (segment ++ TripleMark.delimiter ++ OuterCounter.frame count 0 (InputStateBound.sourceFrame raw))⟩ k =
          ⟨.halted .accept,outputTape raw count segment data⟩ := by
  have h0 := TripleMark.find_left hp (OuterCounter.frame count 0 (InputStateBound.sourceFrame raw)) data
  have h1 := counter_run raw count (.mark :: .mark :: ((.mark :: segment).reverse ++ data))
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs (TripleMark.scanner .left) exitCounter _ _ _
    ((.mark :: segment).length+3) (raw.length+count+4) .accept h0 h1
  exact ⟨k,by simp only [List.length_cons] at hk; omega,by
    simpa only [outputTape,FramedSourceLoop.marked,fromLeft,fromRight,TripleMark.delimiter,
      List.cons_append,List.append_assoc,List.nil_append] using ht⟩

theorem from_parsed (raw suffix : BitString) (M : Σ n, EffNTM n) (data : List Symbol)
    (hp : parseMachine raw=some (M,suffix)) :
    ∃ count segment, TripleMark.Route 0 (.mark :: segment) 0 ∧
      InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)=
        segment ++ TripleMark.delimiter ++ OuterCounter.frame count 0 (InputStateBound.sourceFrame raw) ∧
      ∃ k, k≤(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length+8 ∧
        steps machine ⟨.running machine.start,FramedSourceLoop.marked data
          (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw))⟩ k =
            ⟨.halted .accept,outputTape raw count segment data⟩ := by
  obtain ⟨count,segment,hr,he⟩ := description_frame raw suffix M (InputStateBound.sourceFrame raw) hp
  obtain ⟨k,hk,ht⟩ := run raw count segment data hr
  refine ⟨count,segment,hr,he,k,?_,by simpa only [he] using ht⟩
  rw [he]
  simp only [List.length_append,TripleMark.delimiter,OuterCounter.frame,InputStateBound.sourceFrame,
    List.length_cons,List.length_nil,List.length_replicate,List.length_reverse,List.length_map]
  omega

def preparedData (input : BitString) (clock : Nat) : List Symbol :=
  MarkedFieldOutput.data [input.map bitToSymbol]
    (UnaryFieldOutput.data (ParsedWindowRegisters.fields input clock) 0 [] 0 [])

def rawMachine := seq ParsedWindowRegisters.rawMachine machine
def overheadPolynomial : Polynomial := [1609,640,64]
def rawPolynomial : Polynomial := Polynomial.add ParsedWindowRegisters.rawPolynomial overheadPolynomial

theorem overhead_eval (length : Nat) :
    overheadPolynomial.eval length=64*(length+5)*(length+5)+9 := by
  simp only [overheadPolynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,
    Nat.mul_comm,Nat.mul_left_comm,Nat.reduceMul]
  omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : instanceCode.parse raw=some ((M,input,clock),[])) :
    ∃ count segment, TripleMark.Route 0 (.mark :: segment) 0 ∧
      InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)=
        segment ++ TripleMark.delimiter ++ OuterCounter.frame count 0 (InputStateBound.sourceFrame raw) ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧
          Tape.TapeEquiv actual (outputTape raw count segment (preparedData input clock)) := by
  obtain ⟨a,ha,middle,ht,he⟩ := ParsedWindowRegisters.raw_parsed_run raw input clock M hp
  obtain ⟨⟨M',suffix⟩,hm,_⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨count,segment,hs,hframe,b,hb,hu⟩ := from_parsed raw suffix M' (preparedData input clock) hm
  obtain ⟨actual,hv,he'⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedWindowRegisters.rawMachine machine _ _ _ a b .accept ht hv
  have hspan := ParsedInstanceFields.parsed_span raw input clock M hp
  rw [ParsedInstanceFields.output_span] at hspan
  refine ⟨count,segment,hs,hframe,k,?_,actual,hr,he'⟩
  rw [rawPolynomial,Polynomial.eval_add,overhead_eval]
  omega

theorem raw_reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤rawPolynomial.eval raw.length ∧
      steps rawMachine (initConfig rawMachine raw) k =
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedWindowRegisters.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedWindowRegisters.rawMachine machine _ _ a ht
  exact ⟨k,by simp only [rawPolynomial,Polynomial.eval_add]; omega,hr⟩

theorem polynomial_time : polyTime rawMachine := by
  refine ⟨rawPolynomial,?_⟩
  intro raw
  have hrun : ∃ k, k≤rawPolynomial.eval raw.length ∧ (steps rawMachine (initConfig rawMachine raw) k).IsHalted := by
    cases hp : InstanceSyntax.parse raw with
    | none =>
        obtain ⟨k,hk,ht⟩ := raw_reject_run raw hp
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
    | some value =>
        obtain ⟨M,input,clock⟩ := value
        obtain ⟨_,_,_,_,k,hk,_,ht,_⟩ := raw_parsed_run raw input clock M
          ((InstanceSyntax.parse_spec raw (M,input,clock)).mp hp)
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
  obtain ⟨k,hk,hh⟩ := hrun
  change (steps rawMachine (initConfig rawMachine raw) (rawPolynomial.eval raw.length)).IsHalted
  rw [show rawPolynomial.eval raw.length=k+(rawPolynomial.eval raw.length-k) by omega,
    steps_add,steps_of_halted hh]
  exact hh

end PNP.Intuitionistic.SATArithmetic.ParsedMasterNavigation
