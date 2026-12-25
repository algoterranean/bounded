import PNP.Intuitionistic.ParsedMasterNavigation

/-! Erase the completed parser's validation frames and spent counter, retaining
the original raw master and prepared data. The scanner recognizes the proved
three-mark boundary before erasing the outer counter. Its final blank gap is
part of the master field, so later routines can cross a fixed number of fields. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedWorkspaceCleanup

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.SegmentScan PNP.TM.FramedOutput

set_option maxHeartbeats 2000000

def eraseState (q : Fin 3) : Fin 7 := ⟨q.val+1,by omega⟩

def machine : TM 7 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 2,.mark,.left⟩
    | 1,.mark => ⟨.running 2,.blank,.left⟩
    | 2,.mark => ⟨.running 3,.blank,.left⟩
    | 3,.mark => ⟨.running 4,.blank,.left⟩
    | 1,_ | 2,_ | 3,_ => ⟨.running 1,.blank,.left⟩
    | 4,.zero => ⟨.running 4,.blank,.left⟩
    | 4,.mark => ⟨.running 5,.blank,.right⟩
    | 5,.blank => ⟨.running 5,s,.right⟩
    | 5,.mark => ⟨.running 6,s,.left⟩
    | 6,.blank | 6,.zero | 6,.one => ⟨.running 6,s,.left⟩
    | 6,.mark => ⟨.halted .accept,s,.right⟩
    | _,s => ⟨.halted .reject,s,.stay⟩

theorem erase_route (h : TripleMark.Route q word r) (left right : List Symbol) :
    steps machine ⟨.running (eraseState q),fromLeft (word++left) right⟩ word.length =
      ⟨.running (eraseState r),fromLeft left (List.replicate word.length .blank++right)⟩ := by
  induction h generalizing right with
  | nil => rfl
  | @clean q word r s hs h ih =>
      have ht := step_fromLeft machine (eraseState q) s .blank (.running (eraseState 0))
        (word++left) right (by
          have hq : q=0 ∨ q=1 ∨ q=2 := by omega
          rcases hq with rfl | rfl | rfl <;> cases s <;> simp_all [machine,eraseState])
      have hu := chain (j:=1) ht (ih (.blank::right))
      simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append,
        Nat.add_comm 1] using hu
  | @mark0 word r h ih =>
      have ht := step_fromLeft machine (eraseState 0) .mark .blank (.running (eraseState 1)) (word++left) right rfl
      have hu := chain (j:=1) ht (ih (.blank::right))
      simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append,
        Nat.add_comm 1] using hu
  | @mark1 word r h ih =>
      have ht := step_fromLeft machine (eraseState 1) .mark .blank (.running (eraseState 2)) (word++left) right rfl
      have hu := chain (j:=1) ht (ih (.blank::right))
      simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append,
        Nat.add_comm 1] using hu

def gap (count : Nat) (segment : List Symbol) : Nat := segment.length+count+5
def outputTape (raw : BitString) (padding : Nat) (data : List Symbol) : Tape :=
  fromRight [.mark] (raw.map bitToSymbol++List.replicate padding .blank++ .mark::data)

theorem run (raw : BitString) (count : Nat) (segment data : List Symbol)
    (hp : TripleMark.Route 0 (.mark::segment) 0) :
    steps machine ⟨.running machine.start,FramedSourceLoop.marked data
      (segment++TripleMark.delimiter++OuterCounter.frame count 0 (InputStateBound.sourceFrame raw))⟩
      (3*segment.length+3*count+raw.length+17) =
        ⟨.halted .accept,outputTape raw (gap count segment) data⟩ := by
  have hs : TripleMark.Route 1 segment 0 := by
    cases hp with
    | clean s h => exact False.elim (h rfl)
    | mark0 h => exact h
  let master := InputStateBound.sourceFrame raw
  let outer := OuterCounter.frame count 0 master
  have h0 := step_left machine 0 .mark .mark (.running 2)
    (segment++TripleMark.delimiter++outer) data rfl
  have h1 := erase_route hs (TripleMark.delimiter++outer) (.mark::data)
  have h2 : steps machine ⟨.running 1,fromLeft (TripleMark.delimiter++outer)
      (List.replicate segment.length .blank++ .mark::data)⟩ 3 =
        ⟨.running 4,fromLeft outer (List.replicate (segment.length+3) .blank++ .mark::data)⟩ := by
    simp only [List.replicate_succ]
    rfl
  have h3 := scan_left machine 4 (fun _ => .blank) (List.replicate (count+1) .zero)
    (.mark::master) (List.replicate (segment.length+3) .blank++ .mark::data) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.length_replicate,List.map_replicate,List.reverse_replicate] at h3
  have h4 := step_right machine 4 .mark .blank (.running 5) master
    (List.replicate (gap count segment-1) .blank++ .mark::data) rfl
  have h5 := scan_right machine 5 id (List.replicate (gap count segment-1) .blank)
    (.blank::master) (.mark::data) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.length_replicate,List.map_id,List.reverse_replicate] at h5
  have h6 := step_left machine 5 .mark .mark (.running 6)
    (List.replicate (gap count segment) .blank++master) data rfl
  have h7 := scan_left machine 6 id (List.replicate (gap count segment) .blank)
    master (.mark::data) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.length_replicate,List.map_id,List.reverse_replicate] at h7
  have h8 := scan_bits_left machine 6 raw [.mark]
    (List.replicate (gap count segment) .blank++ .mark::data) (by intro b; cases b <;> rfl)
  have h9 := step_right machine 6 .mark .mark (.halted .accept) []
    (raw.map bitToSymbol++List.replicate (gap count segment) .blank++ .mark::data) rfl
  have houter : outer=List.replicate (count+1) .zero++ .mark::master := by
    simp only [outer,OuterCounter.frame,List.replicate_zero,List.append_nil,List.replicate_succ,List.cons_append]
  have hc : count+1+(segment.length+3)=gap count segment-1 := by unfold gap; omega
  have hr : List.replicate (gap count segment-1) Symbol.blank++ .blank::master=
      List.replicate (gap count segment) .blank++master := by
    rw [←List.singleton_append,←List.append_assoc,←List.replicate_succ',show gap count segment-1+1=gap count segment by unfold gap; omega]
  rw [houter] at h0 h1 h2
  simp only [←List.append_assoc,List.replicate_append_replicate,hc] at h3
  rw [hr] at h5
  simp only [List.append_assoc] at h0 h9
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (j:=1) h0 h1) h2) h3)
    (k:=1) h4) h5) (k:=1) h6) h7) h8) (k:=1) h9
  have he : 1+segment.length+3+(count+1)+1+(gap count segment-1)+1+gap count segment+raw.length+1=
      3*segment.length+3*count+raw.length+17 := by unfold gap; omega
  simpa only [he,outputTape,FramedSourceLoop.marked,List.append_assoc,List.nil_append,
    OuterCounter.frame,List.replicate_zero,List.append_nil,List.replicate_succ,List.cons_append] using ht

theorem from_parsed (raw suffix : BitString) (M : Σ n, EffNTM n) (data : List Symbol)
    (hp : UniversalBoundedNP.parseMachine raw=some (M,suffix)) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤3*(InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
        steps machine ⟨.running machine.start,FramedSourceLoop.marked data
          (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw))⟩ k =
            ⟨.halted .accept,outputTape raw padding data⟩ := by
  obtain ⟨count,segment,hsegment,hr,he⟩ := ParsedMasterNavigation.description_frame_space raw suffix M
    (InputStateBound.sourceFrame raw) hp
  have ht := run raw count segment data hr
  have hl : (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length=
      segment.length+count+raw.length+6 := by
    rw [he]
    simp only [List.length_append,TripleMark.delimiter,OuterCounter.frame,InputStateBound.sourceFrame,
      List.length_cons,List.length_nil,List.length_replicate,List.length_reverse,List.length_map]
    omega
  refine ⟨gap count segment,by unfold gap; omega,by rw [hl]; unfold gap; omega,
    3*segment.length+3*count+raw.length+17,by rw [hl]; omega,?_⟩
  simpa only [he] using ht

def rawMachine : TM 1275 := seq ParsedWindowRegisters.rawMachine machine
def overheadPolynomial : Polynomial := [4803,1920,192]
def rawPolynomial : Polynomial := Polynomial.add ParsedWindowRegisters.rawPolynomial overheadPolynomial

theorem overhead_eval (length : Nat) :
    overheadPolynomial.eval length=3*(64*(length+5)*(length+5)+1) := by
  simp only [overheadPolynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,
    Nat.mul_comm,Nat.mul_left_comm,Nat.reduceMul]
  omega

theorem raw_parsed_run (raw input : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((M,input,clock),[])) :
    ∃ padding, 31≤padding ∧ padding+raw.length+1=
      (InstanceSyntax.descriptionFrame raw (InputStateBound.sourceFrame raw)).length ∧
      ∃ k, k≤rawPolynomial.eval raw.length ∧ ∃ actual,
        steps rawMachine (initConfig rawMachine raw) k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (outputTape raw padding (ParsedMasterNavigation.preparedData input clock)) := by
  obtain ⟨a,ha,middle,ht,he⟩ := ParsedWindowRegisters.raw_parsed_run raw input clock M hp
  obtain ⟨⟨M',suffix⟩,hm,_⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨padding,hgap,hframe,b,hb,hu⟩ := from_parsed raw suffix M' (ParsedMasterNavigation.preparedData input clock) hm
  obtain ⟨actual,hv,he'⟩ := run_of_tapeEquiv machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedWindowRegisters.rawMachine machine _ _ _ a b .accept ht hv
  have hspan := ParsedInstanceFields.parsed_span raw input clock M hp
  rw [ParsedInstanceFields.output_span] at hspan
  refine ⟨padding,hgap,hframe,k,?_,actual,hr,he'⟩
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
        obtain ⟨_,_,_,k,hk,_,ht,_⟩ := raw_parsed_run raw input clock M
          ((InstanceSyntax.parse_spec raw (M,input,clock)).mp hp)
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
  obtain ⟨k,hk,hh⟩ := hrun
  change (steps rawMachine (initConfig rawMachine raw) (rawPolynomial.eval raw.length)).IsHalted
  rw [show rawPolynomial.eval raw.length=k+(rawPolynomial.eval raw.length-k) by omega,
    steps_add,steps_of_halted hh]
  exact hh

end PNP.Intuitionistic.SATArithmetic.ParsedWorkspaceCleanup
