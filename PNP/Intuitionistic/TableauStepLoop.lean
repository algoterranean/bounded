import PNP.Intuitionistic.TableauClockBody

/-! Iterate the reusable adjacent-row cycle with a unary clock on the right.
The clock is processed by the reflected physical counted controller. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauStepLoop

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def position (base states width time : Nat) := base+time*TableauHistory.rowWidth states width

def bits (M : EffNTM n) (old next width : Nat) : Nat → BitString
  | 0 => []
  | time+1 => bits M old next width time++TableauStepCycle.bits M (position old n width time) (position next n width time) width
def growth (M : EffNTM n) (old next width : Nat) : Nat → Nat
  | 0 => 0
  | time+1 => growth M old next width time+TableauStepCycle.growth M (position old n width time) (position next n width time) width
def required (M : EffNTM n) (old next width : Nat) : Nat → Nat
  | 0 => 0
  | time+1 => required M old next width time+TableauStepCycle.required M (position old n width time) (position next n width time) width
def consumed (M : EffNTM n) (old next width count : Nat) :=
  (bits M old next width count).length+2*count*TableauHistory.rowWidth n width

def reflected : TM 115051 := FramedFor.controller TableauClockBody.machine
def machine : TM 115051 := TapeMirror.machine reflected

def contents (M : EffNTM n) (old next width : Nat) (after word : BitString) (gap capacity time : Nat) :=
  TableauClockBody.contents (TableauStepSource.registers (position old n width time) (position next n width time) n width)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++bits M old next width time)
    (gap+growth M old next width time) (capacity-consumed M old next width time)
def inputTape (M : EffNTM n) (old next width : Nat) (after word : BitString) (gap capacity count : Nat) (right : List Symbol) :=
  TapeMirror.tape (FramedSourceLoop.inputTape count (contents M old next width after word gap capacity 0) right)
def outputTape (M : EffNTM n) (old next width : Nat) (after word : BitString) (gap capacity count : Nat) (right : List Symbol) :=
  TapeMirror.tape (FramedSourceLoop.marked (contents M old next width after word gap capacity count)
    (RemoteUnaryAppend.innerFrame count right))

def measure (M : EffNTM n) (old next width count : Nat) (after word : BitString) (gap capacity : Nat) :=
  TransitionHeadLoop.commonSize M old next width after+growth M old next width count+gap+word.length+capacity+count

def polynomial : Polynomial := Polynomial.add
  (Polynomial.mul [0,1] (Polynomial.add TableauClockBody.polynomial [4,2])) [2]

theorem at_succ (base states width time : Nat) :
    position base states width time+TableauHistory.rowWidth states width=position base states width (time+1) := by
  simp only [position,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

theorem consumed_succ (M : EffNTM n) (old next width count : Nat) :
    consumed M old next width (count+1)=consumed M old next width count+
      TableauStepCycle.consumed M (position old n width count) (position next n width count) width := by
  simp only [consumed,bits,TableauStepCycle.consumed,List.length_append,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem consumed_le (M : EffNTM n) (old next width count : Nat) : consumed M old next width count≤required M old next width count := by
  induction count with
  | zero => simp only [consumed,bits,required,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  | succ count ih =>
    have h := TableauStepCycle.consumed_le_required M (position old n width count) (position next n width count) width
    rw [consumed_succ,required]; omega

theorem required_mono (M : EffNTM n) (old next width a b : Nat) (h : a≤b) :
    required M old next width a≤required M old next width b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact Nat.le_refl _
    · have hh := ih (by omega); rw [required]; omega

theorem growth_mono (M : EffNTM n) (old next width a b : Nat) (h : a≤b) :
    growth M old next width a≤growth M old next width b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact Nat.le_refl _
    · have hh := ih (by omega); rw [growth]; omega

theorem common_at (M : EffNTM n) (old next width time : Nat) (after : BitString) :
    TransitionHeadLoop.commonSize M (position old n width time) (position next n width time) width after=
      TransitionHeadLoop.commonSize M old next width after+2*time*TableauHistory.rowWidth n width := by
  simp only [TransitionHeadLoop.commonSize,TransitionStateLoop.commonSize,position,Nat.mul_assoc]
  omega

theorem body_run (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity limit : Nat) (hg : 9≤gap) (hc : required M old next width count≤capacity)
    (hn : measure M old next width count after word gap capacity≤limit)
    (time : Nat) (hi : time<count) (frame : List Symbol) :
    ∃ k, k≤TableauClockBody.polynomial.eval limit ∧ ∃ actual,
      steps TableauClockBody.machine ⟨.running TableauClockBody.machine.start,
        FramedSourceLoop.marked (contents M old next width after word gap capacity time) frame⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (FramedSourceLoop.marked (contents M old next width after word gap capacity (time+1)) frame) := by
  have hreq := required_mono M old next width (time+1) count (by omega)
  have hcons := consumed_le M old next width time
  have hcbody : TableauStepCycle.required M (position old n width time) (position next n width time) width≤capacity-consumed M old next width time := by
    simp only [required] at hreq; omega
  have hcap : consumed M old next width time≤capacity := by simp only [required] at hreq; omega
  have hgr := growth_mono M old next width (time+1) count (by omega)
  have hmeasure : TransitionHeadLoop.measure M (position old n width time) (position next n width time) width (List.range width)
      after (word++bits M old next width time) (gap+growth M old next width time) (capacity-consumed M old next width time)≤limit := by
    simp only [TransitionHeadLoop.measure,common_at,List.length_append]
    change _+TableauStepCycle.growth M (position old n width time) (position next n width time) width+_+_+_≤limit
    simp only [growth] at hgr
    simp only [measure] at hn
    simp only [consumed] at hcap ⊢
    omega
  obtain ⟨k,hk,actual,ht,heq⟩ := TableauClockBody.run M (position old n width time) (position next n width time) width after
    (word++bits M old next width time) (gap+growth M old next width time) (capacity-consumed M old next width time) limit frame
    (by omega) hcbody hmeasure
  rw [TableauStepCycle.advanced_registers,at_succ,at_succ] at heq
  have hcapEq : capacity-consumed M old next width time-
      TableauStepCycle.consumed M (position old n width time) (position next n width time) width=capacity-consumed M old next width (time+1) := by
    rw [consumed_succ]; omega
  rw [hcapEq] at heq
  refine ⟨k,hk,actual,ht,?_⟩
  simpa only [contents,bits,growth,List.append_assoc,Nat.add_assoc] using heq

theorem run (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol) (hg : 9≤gap)
    (hc : required M old next width count≤capacity)
    (hn : measure M old next width count after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width after word gap capacity count right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (outputTape M old next width after word gap capacity count right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := FramedSourceLoopEquiv.run TableauClockBody.machine
    (contents M old next width after word gap capacity) count (TableauClockBody.polynomial.eval limit) right
    (body_run M old next width count after word gap capacity limit hg hc hn)
  have hr := congrArg TapeMirror.config ht
  rw [← TapeMirror.steps] at hr
  refine ⟨k,?_,TapeMirror.tape actual,hr,⟨heq.1,heq.2.2,heq.2.1⟩⟩
  have hcount : count≤limit := by simp only [measure] at hn; omega
  have hb := Nat.mul_le_mul hcount (show TableauClockBody.polynomial.eval limit+2*count+4≤TableauClockBody.polynomial.eval limit+(4+limit*2) by omega)
  simp only [polynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.zero_add]
  omega

theorem source (M : EffNTM n) (old next width count : Nat) (rest : LocalConstraints.System) :
    bits M old next width count++SystemWriter.source rest=SystemWriter.source
      (((List.range count).flatMap fun time => TableauStep.constraints M (position old n width time) (position next n width time) width)++rest) := by
  induction count generalizing rest with
  | zero => rfl
  | succ count ih =>
    rw [bits,List.append_assoc,TableauStepCycle.source,ih,List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem history_source (M : EffNTM n) (width count : Nat) (rest : LocalConstraints.System) :
    bits M 0 (TableauHistory.rowWidth n width) width count++SystemWriter.source rest=
      SystemWriter.source (TableauHistory.steps M width count++rest) := by
  have he (time : Nat) : position (TableauHistory.rowWidth n width) n width time=TableauHistory.base n width (time+1) := by
    simp only [position,TableauHistory.base,Nat.add_mul,Nat.one_mul]; omega
  have h := source M 0 (TableauHistory.rowWidth n width) width count rest
  simp only [he] at h
  simpa only [TableauHistory.steps,position,Nat.zero_add,TableauHistory.base] using h

def sourceSize (M : EffNTM n) (old next width count : Nat) (after : BitString) :=
  TransitionHeadLoop.commonSize M old next width after+count
def preparedSize (M : EffNTM n) (old next width count : Nat) (after word : BitString) (gap capacity : Nat) :=
  sourceSize M old next width count after+gap+word.length+capacity

def pairSizePolynomial : Polynomial := [0,5,10]
def pairGrowthPolynomial : Polynomial := [0,0,0,4,4]
def growthPolynomial : Polynomial := Polynomial.mul [0,1] (Polynomial.compose pairGrowthPolynomial pairSizePolynomial)
def workspacePolynomial : Polynomial := Polynomial.mul [0,1] (Polynomial.compose TableauStepCycle.workspacePolynomial pairSizePolynomial)
def expansion : Polynomial := Polynomial.add [0,1] growthPolynomial
def preparedPolynomial : Polynomial := Polynomial.compose polynomial expansion

theorem pairSizePolynomial_eval (limit : Nat) : pairSizePolynomial.eval limit=10*limit*limit+5*limit := by
  simp [pairSizePolynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
theorem pairGrowthPolynomial_eval (limit : Nat) : pairGrowthPolynomial.eval limit=limit*TransitionHeadLoop.headGrowth limit := by
  simp only [pairGrowthPolynomial,Polynomial.eval,TransitionHeadLoop.headGrowth,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
  simp only [Nat.mul_assoc,Nat.mul_comm]
  omega

theorem pair_size_le (M : EffNTM n) (old next width count time : Nat) (after : BitString) (limit : Nat)
    (hn : sourceSize M old next width count after≤limit) (ht : time≤count) :
    TransitionHeadLoop.commonSize M (position old n width time) (position next n width time) width after≤pairSizePolynomial.eval limit := by
  have hb : n+width≤TransitionHeadLoop.commonSize M old next width after := by
    simp only [TransitionHeadLoop.commonSize,TransitionStateLoop.commonSize]; omega
  have hs : TableauHistory.rowWidth n width≤5*limit+2 := by
    simp only [sourceSize] at hn
    simp only [TableauHistory.rowWidth]; omega
  have hi : time≤limit := by simp only [sourceSize] at hn; omega
  have hm := Nat.mul_le_mul hi hs
  have he : limit*(5*limit+2)=5*limit*limit+2*limit := by simp [Nat.mul_add,Nat.mul_comm]
  rw [he] at hm
  rw [common_at,pairSizePolynomial_eval]
  simp only [sourceSize] at hn
  simp only [Nat.mul_assoc] at hm ⊢
  omega

theorem data_bounds (M : EffNTM n) (old next width count : Nat) (after : BitString) (limit : Nat)
    (hn : sourceSize M old next width count after≤limit) :
    growth M old next width count≤growthPolynomial.eval limit ∧
      required M old next width count≤workspacePolynomial.eval limit := by
  let pairLimit := pairSizePolynomial.eval limit
  have hpair (time : Nat) (ht : time≤count) :
      TableauStepCycle.growth M (position old n width time) (position next n width time) width≤pairGrowthPolynomial.eval pairLimit ∧
      TableauStepCycle.required M (position old n width time) (position next n width time) width≤TableauStepCycle.workspacePolynomial.eval pairLimit := by
    have hp := pair_size_le M old next width count time after limit hn ht
    have hw := TransitionHeadLoop.width_le M (position old n width time) (position next n width time) width after
    have hg := (TransitionHeadLoop.data_bounds M (position old n width time) (position next n width time) width (List.range width) after pairLimit hp
      (by rw [List.length_range]; omega) (fun head hh => Nat.le_of_lt (List.mem_range.mp hh))).1
    constructor
    · rw [pairGrowthPolynomial_eval]
      exact hg
    · exact TableauStepCycle.required_bound M (position old n width time) (position next n width time) width after pairLimit hp
  have hsum (time : Nat) (ht : time≤count) :
      growth M old next width time≤time*pairGrowthPolynomial.eval pairLimit ∧
      required M old next width time≤time*TableauStepCycle.workspacePolynomial.eval pairLimit := by
    induction time with
    | zero => simp only [growth,required,Nat.zero_mul,Nat.le_refl,and_self]
    | succ time ih =>
      have hprev := ih (by omega)
      have hcurrent := hpair time (by omega)
      simp only [growth,required,Nat.add_mul,Nat.one_mul]
      exact ⟨by omega,by omega⟩
  have hcount : count≤limit := by simp only [sourceSize] at hn; omega
  have hg := Nat.mul_le_mul_right (pairGrowthPolynomial.eval pairLimit) hcount
  have hr := Nat.mul_le_mul_right (TableauStepCycle.workspacePolynomial.eval pairLimit) hcount
  have hh := hsum count (Nat.le_refl count)
  dsimp only [pairLimit] at hg hr hh
  simp only [growthPolynomial,workspacePolynomial,Polynomial.eval_mul,Polynomial.eval_compose,
    Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one]
  exact ⟨by omega,by omega⟩

theorem measure_le (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity limit : Nat) (hn : preparedSize M old next width count after word gap capacity≤limit) :
    measure M old next width count after word gap capacity≤expansion.eval limit := by
  have hs : sourceSize M old next width count after≤limit := by simp only [preparedSize] at hn; omega
  have hg := (data_bounds M old next width count after limit hs).1
  rw [expansion,Polynomial.eval_add]
  simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one]
  simp only [measure,preparedSize,sourceSize] at hn ⊢
  omega

theorem run_prepared (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol) (hg : 9≤gap)
    (hc : required M old next width count≤capacity)
    (hn : preparedSize M old next width count after word gap capacity≤limit) :
    ∃ k, k≤preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width after word gap capacity count right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (outputTape M old next width after word gap capacity count right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width count after word gap capacity (expansion.eval limit) right hg hc
    (measure_le M old next width count after word gap capacity limit hn)
  exact ⟨k,by simpa only [preparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

def enter : TM 14 := seq TransitionActionAdvance.enter (FixedFrameScan.rightMachine 12)
def leave : TM 24 := seq (MarkedFieldOutput.backward 11) ThreeIndexSetup.exit
def complete : TM 115089 := seq enter (seq machine leave)
def completePolynomial : Polynomial := Polynomial.add polynomial [38,3]
def completePreparedPolynomial : Polynomial := Polynomial.compose completePolynomial expansion

theorem contents_zero (M : EffNTM n) (old next width : Nat) (after word : BitString) (gap capacity : Nat) :
    contents M old next width after word gap capacity 0=TableauClockBody.contents (TableauStepSource.registers old next n width)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity := by
  simp only [contents,position,Nat.zero_mul,Nat.add_zero,bits,List.append_nil,growth,consumed,
    List.length_nil,Nat.mul_zero,Nat.sub_zero]

theorem enter_run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity count : Nat) (right : List Symbol) :
    ∃ k, k≤MarkedFieldOutput.volume (TableauClockBody.fields (TableauStepSource.registers old next n width)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity)+count+14 ∧
      steps enter ⟨.running enter.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity
        (RemoteUnaryAppend.innerFrame count right)⟩ k=
        ⟨.halted .accept,inputTape M old next width after word gap capacity count right⟩ := by
  let r := TableauStepSource.registers old next n width
  let master := UniversalBoundedNP.encodeMachine ⟨n,M⟩++after
  let fs := TableauClockBody.fields r master word gap capacity++[List.replicate count Symbol.one]
  have hdata : MarkedFieldOutput.data fs right=TransitionIndexSetup.source r master word gap capacity 0 (RemoteUnaryAppend.innerFrame count right) := by
    rw [MarkedFieldOutput.data_append]
    exact TableauClockBody.data_eq r master word gap capacity (RemoteUnaryAppend.innerFrame count right)
  have hclean : FixedFrameScan.Clean fs := MarkedFieldOutput.clean_append (TableauClockBody.fields_clean r master word gap capacity)
    (MarkedFieldOutput.unary_clean [count])
  have hlen : fs.length=12 := by simp only [fs,List.length_append,TableauClockBody.fields_length,List.length_cons,List.length_nil]
  have hnonempty : ∃ first later, TransitionIndexSetup.source r master word gap capacity 0 (RemoteUnaryAppend.innerFrame count right)=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hnonempty
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity 0 (RemoteUnaryAppend.innerFrame count right)⟩ 1=
      ⟨.halted .accept,MarkedFieldOutput.tape fs right []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,MarkedFieldOutput.tape,hdata,hs] using TransitionActionAdvance.enter_run first later []
  have h1 := MarkedFieldOutput.forward_run fs right [] hclean
  rw [hlen] at h1
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter (FixedFrameScan.rightMachine 12) _ _ _ 1
    (MarkedFieldOutput.volume fs+12+1) .accept h0 h1
  refine ⟨k,?_,?_⟩
  · change k≤MarkedFieldOutput.volume (TableauClockBody.fields r master word gap capacity)+count+14
    simp only [fs,MarkedFieldOutput.volume_append,MarkedFieldOutput.volume_cons,List.length_replicate,show MarkedFieldOutput.volume []=0 from rfl] at hk
    omega
  · have hf : MarkedFieldOutput.frame fs []=RemoteUnaryAppend.innerFrame count (TableauClockBody.contents r master word gap capacity) := by
      dsimp only [fs]
      rw [MarkedTailIncrement.frame_append]
      simp only [MarkedFieldOutput.frame,List.reverse_replicate]
      rfl
    rw [hf] at hr
    simpa only [inputTape,contents_zero] using hr

theorem leave_run (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity : Nat) (right : List Symbol) :
    ∃ k, k≤MarkedFieldOutput.volume (TableauClockBody.fields (TableauStepSource.registers (position old n width count) (position next n width count) n width)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++bits M old next width count)
      (gap+growth M old next width count) (capacity-consumed M old next width count))+24 ∧
      steps leave ⟨.running leave.start,outputTape M old next width after word gap capacity count right⟩ k=
        ⟨.halted .accept,TransitionStateLoop.inputTape M (position old n width count) (position next n width count) width 0 0
          after (word++bits M old next width count) (gap+growth M old next width count)
          (capacity-consumed M old next width count) (RemoteUnaryAppend.innerFrame count right)⟩ := by
  let r := TableauStepSource.registers (position old n width count) (position next n width count) n width
  let master := UniversalBoundedNP.encodeMachine ⟨n,M⟩++after
  let output := word++bits M old next width count
  let finalGap := gap+growth M old next width count
  let finalCapacity := capacity-consumed M old next width count
  let tail := RemoteUnaryAppend.innerFrame count right
  obtain ⟨a,ha,ht⟩ := MarkedFieldOutput.backward_run (TableauClockBody.fields r master output finalGap finalCapacity) tail []
    (TableauClockBody.fields_clean r master output finalGap finalCapacity)
  rw [TableauClockBody.fields_length] at ht ha
  have hu : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      MarkedFieldOutput.tape (TableauClockBody.fields r master output finalGap finalCapacity) tail []⟩ 1=
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master output finalGap finalCapacity 0 tail⟩ := by
    simpa only [MarkedFieldOutput.tape,TableauClockBody.data_eq,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master output finalGap finalCapacity 0 tail) []
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldOutput.backward 11) ThreeIndexSetup.exit _ _ _ a 1 .accept ht hu
  exact ⟨k,by change k≤MarkedFieldOutput.volume (TableauClockBody.fields r master output finalGap finalCapacity)+24; omega,hr⟩

theorem complete_run (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol) (hg : 9≤gap)
    (hc : required M old next width count≤capacity)
    (hn : measure M old next width count after word gap capacity≤limit) :
    ∃ k, k≤completePolynomial.eval limit ∧ ∃ actual,
      steps complete ⟨.running complete.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity
        (RemoteUnaryAppend.innerFrame count right)⟩ k=⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M (position old n width count) (position next n width count) width 0 0
            after (word++bits M old next width count) (gap+growth M old next width count)
            (capacity-consumed M old next width count) (RemoteUnaryAppend.innerFrame count right)) := by
  obtain ⟨a,ha,ht⟩ := enter_run M old next width after word gap capacity count right
  obtain ⟨b,hb,middle,hu,heq⟩ := run M old next width count after word gap capacity limit right hg hc hn
  obtain ⟨c,hcc,hv⟩ := leave_run M old next width count after word gap capacity right
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv leave heq hv
  obtain ⟨bc,hbc,huv⟩ := seq_bounded_runs machine leave _ _ _ b c .accept hu hactual
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs enter (seq machine leave) _ _ _ a bc .accept ht huv
  refine ⟨k,?_,actual,hr,hphysical⟩
  have hctx := TableauStepSource.context_size M old next width after
  change (TransitionDecodedCycle.context (TableauStepSource.registers old next n width)).sum+
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+7≤_ at hctx
  have hcons := consumed_le M old next width count
  have hsum : (TransitionDecodedCycle.context (TableauStepSource.registers (position old n width count) (position next n width count) n width)).sum=
      (TransitionDecodedCycle.context (TableauStepSource.registers old next n width)).sum+2*count*TableauHistory.rowWidth n width := by
    simp only [TransitionDecodedCycle.context,TableauStepSource.registers,TransitionStateLoop.registers,position,
      List.sum_cons,List.sum_nil,Nat.mul_assoc]; omega
  rw [TableauClockBody.fields_volume] at ha hcc
  rw [hsum] at hcc
  simp only [List.length_append] at hctx ha hcc
  simp only [measure] at hn
  simp only [consumed] at hcons hcc
  rw [completePolynomial,Polynomial.eval_add]
  simp only [Polynomial.eval]
  omega

theorem complete_run_prepared (M : EffNTM n) (old next width count : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol) (hg : 9≤gap)
    (hc : required M old next width count≤capacity)
    (hn : preparedSize M old next width count after word gap capacity≤limit) :
    ∃ k, k≤completePreparedPolynomial.eval limit ∧ ∃ actual,
      steps complete ⟨.running complete.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity
        (RemoteUnaryAppend.innerFrame count right)⟩ k=⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M (position old n width count) (position next n width count) width 0 0
            after (word++bits M old next width count) (gap+growth M old next width count)
            (capacity-consumed M old next width count) (RemoteUnaryAppend.innerFrame count right)) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := complete_run M old next width count after word gap capacity (expansion.eval limit) right hg hc
    (measure_le M old next width count after word gap capacity limit hn)
  exact ⟨k,by simpa only [completePreparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

end PNP.Intuitionistic.SATArithmetic.TableauStepLoop
