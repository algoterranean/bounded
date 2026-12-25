import PNP.Intuitionistic.TableauStepCycle
import PNP.TM.FramedSourceLoopEquiv

/-! Reach the reusable adjacent-row cycle from an exterior clock on its right.
Reflection makes the clock the outer source of the existing counted controller.
The whole changing tableau workspace is then the controller's inner data. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauClockBody

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput FixedFrameScan

def fields (r : Registers) (master word : BitString) (gap capacity : Nat) :=
  [TransitionIndexSetup.span master gap]++unary (TransitionDecodedCycle.context r++[0])++
    [MarkedTailIncrement.field word capacity,[]]
def atClock (r : Registers) (master word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  FramedSourceLoop.marked right (frame (fields r master word gap capacity) [])
def contents (r : Registers) (master word : BitString) (gap capacity : Nat) :=
  frame (fields r master word gap capacity) []

def returning : TM 13 := seq TransitionActionAdvance.enter (rightMachine 11)
def generating : TM 115022 := seq TableauStepCycle.machine returning
def fromMaster : TM 115023 := seq ThreeIndexSetup.exit generating
def physical : TM 115046 := seq (backward 11) fromMaster
def machine : TM 115046 := TapeMirror.machine physical
def polynomial : Polynomial := Polynomial.add TableauStepCycle.polynomial [37,2]

theorem fields_length (r : Registers) (master word : BitString) (gap capacity : Nat) :
    (fields r master word gap capacity).length=11 := by
  simp only [fields,List.length_append,unary_length,show (TransitionDecodedCycle.context r).length=7 from rfl,
    List.length_cons,List.length_nil]

theorem fields_volume (r : Registers) (master word : BitString) (gap capacity : Nat) :
    volume (fields r master word gap capacity)=master.length+gap+(TransitionDecodedCycle.context r).sum+word.length+capacity := by
  simp only [fields,volume_append,volume_cons,unary_volume,TransitionIndexSetup.span,MarkedTailIncrement.field,
    List.length_append,List.length_map,List.length_replicate,List.sum_append_nat,List.sum_cons,List.sum_nil,
    List.length_nil,show volume []=0 by rfl,Nat.add_zero]
  omega

theorem fields_clean (r : Registers) (master word : BitString) (gap capacity : Nat) : Clean (fields r master word gap capacity) := by
  apply clean_append
  · apply clean_append
    · intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap
    · exact unary_clean _
  · intro f hf s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact MarkedTailIncrement.field_clean word capacity _ (List.mem_singleton_self _) s hs
    · cases hs

theorem data_eq (r : Registers) (master word : BitString) (gap capacity : Nat) (right : List Symbol) :
    data (fields r master word gap capacity) right=TransitionIndexSetup.source r master word gap capacity 0 right := by
  simp only [fields,data_append,data,unary,List.map_append,List.map_cons,List.map_nil,
    ← unary_data,TransitionIndexSetup.source,TransitionIndexSetup.persistent,RemoteAdd.suffix,
    MarkedTailIncrement.field,List.replicate_zero,List.nil_append,List.append_assoc]

theorem physical_run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : TableauStepCycle.required M old next width≤capacity)
    (hn : TransitionHeadLoop.measure M old next width (List.range width) after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps physical ⟨.running physical.start,atClock (TableauStepSource.registers old next n width)
        (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (atClock (TableauRowAdvance.result (TableauStepSource.registers old next n width))
            (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++TableauStepCycle.bits M old next width)
            (gap+TableauStepCycle.growth M old next width) (capacity-TableauStepCycle.consumed M old next width) right) := by
  let r := TableauStepSource.registers old next n width
  let master := UniversalBoundedNP.encodeMachine ⟨n,M⟩++after
  let output := word++TableauStepCycle.bits M old next width
  let nextGap := gap+TableauStepCycle.growth M old next width
  let nextCapacity := capacity-TableauStepCycle.consumed M old next width
  let r' := TableauRowAdvance.result r
  obtain ⟨a,ha,ht⟩ := backward_run (fields r master word gap capacity) right [] (fields_clean r master word gap capacity)
  rw [fields_length] at ht
  have h1 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,tape (fields r master word gap capacity) right []⟩ 1=
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master word gap capacity 0 right⟩ := by
    simpa only [tape,data_eq,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master word gap capacity 0 right) []
  obtain ⟨b,hb,middle,hu,heq⟩ := TableauStepCycle.run M old next width after word gap capacity limit right hg hc hn
  have hregs := TableauStepCycle.advanced_registers old next n width
  change Tape.TapeEquiv middle (TransitionIndexSetup.inputTape
    (TableauStepSource.registers (old+TableauHistory.rowWidth n width) (next+TableauHistory.rowWidth n width) n width)
    master output nextGap nextCapacity 0 right) at heq
  rw [← hregs] at heq
  have hnonempty : ∃ first later, TransitionIndexSetup.source r' master output nextGap nextCapacity 0 right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master nextGap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hsource⟩ := hnonempty
  have h2 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r' master output nextGap nextCapacity 0 right⟩ 1=
      ⟨.halted .accept,tape (fields r' master output nextGap nextCapacity) right []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,data_eq,hsource] using TransitionActionAdvance.enter_run first later []
  have h3 := forward_run (fields r' master output nextGap nextCapacity) right [] (fields_clean r' master output nextGap nextCapacity)
  rw [fields_length] at h3
  obtain ⟨c,hcc,hreturn⟩ := seq_bounded_runs TransitionActionAdvance.enter (rightMachine 11) _ _ _ 1
    (volume (fields r' master output nextGap nextCapacity)+11+1) .accept h2 h3
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv returning heq hreturn
  obtain ⟨bc,hbc,hgen⟩ := seq_bounded_runs TableauStepCycle.machine returning _ _ _ b c .accept hu hactual
  obtain ⟨d,hd,hentry⟩ := seq_bounded_runs ThreeIndexSetup.exit generating _ _ _ 1 bc .accept h1 hgen
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (backward 11) fromMaster _ _ _ a d .accept ht hentry
  refine ⟨k,?_,actual,hr,hphysical⟩
  have hcons := TableauStepCycle.consumed_le_required M old next width
  have hctx := TableauStepSource.context_size M old next width after
  change (TransitionDecodedCycle.context r).sum+master.length+7≤_ at hctx
  have hsum : (TransitionDecodedCycle.context r').sum=(TransitionDecodedCycle.context r).sum+2*TableauHistory.rowWidth n width :=
    TableauBaseIncrement.shifted_sum r (TableauHistory.rowWidth n width)
  have hv0 : volume (fields r master word gap capacity)≤limit := by
    rw [fields_volume]
    simp only [TransitionHeadLoop.measure] at hn; omega
  have hv1 : volume (fields r' master output nextGap nextCapacity)≤limit := by
    rw [fields_volume,hsum]
    simp only [output,List.length_append,nextGap,nextCapacity,TableauStepCycle.consumed]
    simp only [TransitionHeadLoop.measure] at hn
    change (TableauStepCycle.bits M old next width).length+2*TableauHistory.rowWidth n width+1≤_ at hcons
    change _+TableauStepCycle.growth M old next width+gap+word.length+capacity≤limit at hn
    omega
  rw [fields_length] at ha
  rw [polynomial,Polynomial.eval_add]
  simp only [Polynomial.eval]; omega

theorem run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (frame : List Symbol)
    (hg : 9≤gap) (hc : TableauStepCycle.required M old next width≤capacity)
    (hn : TransitionHeadLoop.measure M old next width (List.range width) after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,FramedSourceLoop.marked
        (contents (TableauStepSource.registers old next n width) (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity) frame⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (FramedSourceLoop.marked (contents (TableauRowAdvance.result (TableauStepSource.registers old next n width))
            (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++TableauStepCycle.bits M old next width)
            (gap+TableauStepCycle.growth M old next width) (capacity-TableauStepCycle.consumed M old next width)) frame) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := physical_run M old next width after word gap capacity limit frame hg hc hn
  have h := congrArg TapeMirror.config ht
  rw [← TapeMirror.steps] at h
  exact ⟨k,hk,TapeMirror.tape actual,h,⟨heq.1,heq.2.2,heq.2.1⟩⟩

end PNP.Intuitionistic.SATArithmetic.TableauClockBody
