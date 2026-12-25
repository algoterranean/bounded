import PNP.Intuitionistic.TransitionHaltSource
import PNP.Intuitionistic.FrameSourceLoop

/-! Generate all unchanged-cell constraints directly from the retained
seven-field transition context. Temporary indices are computed on tape,
advanced by the frame loop, then erased; only emitted bits consume capacity. -/
namespace PNP.Intuitionistic.SATArithmetic.FrameContextSource

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems TransitionPositionSource
open UnaryFieldOutput

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def context := TransitionDecodedCycle.context
def headBase (r : Registers) := TableauRow.headBase r.old r.states
def oldCell (r : Registers) := TableauRow.cellBase r.old r.states r.width 0
def nextCell (r : Registers) := TableauRow.cellBase r.next r.states r.width 0
def initialFields (r : Registers) := [r.width,headBase r,oldCell r]
def finalFields (r : Registers) := [r.width,headBase r+r.width,oldCell r+4*r.width]
def finalBase (r : Registers) := nextCell r+4*r.width

def program : UnaryRegisterProgram.Program 7 :=
  .add ⟨3,by decide⟩ <| .save <|
  .add ⟨0,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .save <|
  .add ⟨0,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .add ⟨3,by decide⟩ <| .save <|
  .add ⟨1,by decide⟩ <| .add ⟨2,by decide⟩ <| .offset 2 <| .add ⟨3,by decide⟩ .done

def prepare : TM 738 := UnaryRegisterProgram.machine program
def generator : TM 1131 := seq FrameSourceLoop.machine RemoteUnaryAppend.outward
def generate : TM 1159 := through generator 7
def cleanup : TM 135 := through (UnaryBankClear.machine 3) 7
def body : TM 2032 := seq prepare (seq generate cleanup)
def machine : TM 2038 := seq TransitionActionAdvance.enter
  (seq (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit)
def bits (r : Registers) := FrameSourceLoop.bits (headBase r) (oldCell r) (nextCell r) r.width
def frameSpace (r : Registers) := FrameSourceLoop.space (headBase r) (oldCell r) (nextCell r) r.width
def allocated (r : Registers) := (initialFields r).sum+3+nextCell r
def required (r : Registers) := allocated r+frameSpace r+1
def prepareRuntime (r : Registers) (written : Nat) :=
  UnaryRegisterProgram.runtime program (context r) 0 written
def generateRuntime (r : Registers) (written : Nat) :=
  FrameSourceLoop.runtime (headBase r) (oldCell r) (nextCell r) r.width written+
    r.width+2+2*(context r).sum+28
def cleanupRuntime (r : Registers) (written : Nat) :=
  UnaryBankClear.runtime (finalFields r) (finalBase r) written+2*(context r).sum+28
def bodyRuntime (r : Registers) (written : Nat) :=
  prepareRuntime r written+generateRuntime r written+cleanupRuntime r (written+(bits r).length)
def runtime (r : Registers) (master : BitString) (gap written : Nat) :=
  bodyRuntime r written+2*(master.length+gap)+6

theorem eval_program (r : Registers) :
    UnaryRegisterProgram.eval program (context r) 0=(context r++initialFields r,nextCell r) := by
  simp only [program,UnaryRegisterProgram.eval,UnaryFieldArithmetic.lookup,context,
    TransitionDecodedCycle.context,List.cons_append,List.nil_append,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,initialFields,headBase,oldCell,nextCell,
    TableauRow.headBase,TableauRow.cellBase,Nat.zero_add,Nat.mul_zero,Nat.add_zero]

theorem allocated_eq (r : Registers) :
    UnaryRegisterProgram.space program (context r) 0=allocated r := by
  have h := UnaryRegisterProgram.eval_measure program (context r) 0
  rw [eval_program] at h
  simp only [List.sum_append_nat,List.length_append,show (initialFields r).length=3 from rfl,allocated] at h ⊢
  omega

theorem freed_eq (r : Registers) :
    UnaryBankClear.freed (finalFields r) (finalBase r)=allocated r+9*r.width := by
  simp only [UnaryBankClear.freed,finalFields,finalBase,allocated,initialFields,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  omega

theorem prepare_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : allocated r+1≤capacity) :
    ∃ k, k≤prepareRuntime r word.length ∧
      steps prepare ⟨.running prepare.start,tape (context r) 0 word capacity left right⟩ k=
        ⟨.halted .accept,tape (context r++initialFields r) (nextCell r) word (capacity-allocated r) left right⟩ := by
  obtain ⟨k,hk,ht⟩ := UnaryRegisterProgram.run program (context r) 0 word (capacity-allocated r-1) left right rfl
  rw [allocated_eq,eval_program,show allocated r+(capacity-allocated r-1)+1=capacity by omega,
    show capacity-allocated r-1+1=capacity-allocated r by omega] at ht
  exact ⟨k,hk,ht⟩

theorem generator_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : frameSpace r+1≤capacity) :
    ∃ k, k≤FrameSourceLoop.runtime (headBase r) (oldCell r) (nextCell r) r.width word.length+r.width+2 ∧
      steps generator ⟨.running generator.start,tape (initialFields r) (nextCell r) word capacity left right⟩ k=
        ⟨.halted .accept,tape (finalFields r) (finalBase r) (word++bits r) (capacity-frameSpace r) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := FrameSourceLoop.run r.width (headBase r) (oldCell r) (nextCell r) word
    (capacity-frameSpace r-1) left right
  change steps FrameSourceLoop.machine ⟨.running FrameSourceLoop.machine.start,
    tape (initialFields r) (nextCell r) word (frameSpace r+(capacity-frameSpace r-1)+1) left right⟩ a=
    ⟨.halted .accept,tape [headBase r+r.width,oldCell r+4*r.width] (finalBase r)
      (word++bits r) (capacity-frameSpace r-1+1) (RemoteUnaryAppend.innerFrame r.width left) right⟩ at ht
  rw [show frameSpace r+(capacity-frameSpace r-1)+1=capacity by omega,
    show capacity-frameSpace r-1+1=capacity-frameSpace r by omega] at ht
  have hu := FramedSourceLoop.outward_run r.width
    (data [headBase r+r.width,oldCell r+4*r.width] (finalBase r) (word++bits r) (capacity-frameSpace r) right) left
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs FrameSourceLoop.machine RemoteUnaryAppend.outward _ _ _ a (r.width+2) .accept ht hu
  exact ⟨k,by omega,hr⟩

theorem generate_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : frameSpace r+1≤capacity) :
    ∃ k, k≤generateRuntime r word.length ∧
      steps generate ⟨.running generate.start,tape (context r++initialFields r) (nextCell r) word capacity left right⟩ k=
        ⟨.halted .accept,tape (context r++finalFields r) (finalBase r) (word++bits r) (capacity-frameSpace r) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := generator_run r word capacity (frame (context r) left) right hc
  obtain ⟨k,hk,hr⟩ := through_transform_run generator (context r) (initialFields r) (finalFields r)
    (nextCell r) (finalBase r) word (word++bits r) capacity (capacity-frameSpace r) left right a ht
  exact ⟨k,by change k≤_+_+2+2*(context r).sum+28; change k≤a+2*(context r).sum+4*7 at hk; omega,hr⟩

theorem cleanup_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : 1≤capacity) :
    ∃ k, k≤cleanupRuntime r word.length ∧
      steps cleanup ⟨.running cleanup.start,tape (context r++finalFields r) (finalBase r) word capacity left right⟩ k=
        ⟨.halted .accept,tape (context r) 0 word (capacity+allocated r+9*r.width) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := UnaryBankClear.run (finalFields r) (finalBase r) word (capacity-1) (frame (context r) left) right
  rw [freed_eq,show capacity-1+1=capacity by omega,
    show capacity-1+(allocated r+9*r.width)+1=capacity+allocated r+9*r.width by omega] at ht
  obtain ⟨k,hk,hr⟩ := through_transform_run (UnaryBankClear.machine 3) (context r) (finalFields r) []
    (finalBase r) 0 word word capacity (capacity+allocated r+9*r.width) left right a ht
  rw [List.append_nil] at hr
  exact ⟨k,by change k≤_+2*(context r).sum+28; change k≤a+2*(context r).sum+4*7 at hk; omega,hr⟩

theorem bits_le_required (r : Registers) : (bits r).length+1≤required r := by
  simp only [required,frameSpace,FrameSourceLoop.space,bits]
  omega

theorem body_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : required r≤capacity) :
    ∃ k, k≤bodyRuntime r word.length ∧
      steps body ⟨.running body.start,tape (context r) 0 word capacity left right⟩ k=
        ⟨.halted .accept,tape (context r) 0 (word++bits r) (capacity-(bits r).length) left right⟩ := by
  have h0 : allocated r+1≤capacity := by simp only [required] at hc; omega
  have h1 : frameSpace r+1≤capacity-allocated r := by simp only [required] at hc; omega
  have h2 : 1≤capacity-allocated r-frameSpace r := by omega
  obtain ⟨a,ha,ht⟩ := prepare_run r word capacity left right h0
  obtain ⟨b,hb,hu⟩ := generate_run r word (capacity-allocated r) left right h1
  obtain ⟨c,hc',hv⟩ := cleanup_run r (word++bits r) (capacity-allocated r-frameSpace r) left right h2
  have he : capacity-allocated r-frameSpace r+allocated r+9*r.width=capacity-(bits r).length := by
    simp only [frameSpace,FrameSourceLoop.space,bits] at *
    omega
  rw [he] at hv
  obtain ⟨bc,hbc,hw⟩ := seq_bounded_runs generate cleanup _ _ _ b c .accept hu hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs prepare (seq generate cleanup) _ _ _ a bc .accept ht hw
  exact ⟨k,by simp only [bodyRuntime,List.length_append] at *; omega,hr⟩

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : required r≤capacity) :
    ∃ k, k≤runtime r master gap word.length ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master (word++bits r) gap (capacity-(bits r).length) action right⟩ := by
  let span := TransitionIndexSetup.span master gap
  let tail := TransitionIndexSetup.persistent action right
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have hd : MarkedFieldOutput.data [span] (data (context r) 0 word capacity tail)=
      TransitionIndexSetup.source r master word gap capacity action right := rfl
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1=
      ⟨.halted .accept,MarkedFieldOutput.tape [span] (data (context r) 0 word capacity tail) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,MarkedFieldOutput.tape,hd,hs] using
      TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,ht⟩ := body_run r word capacity (MarkedFieldOutput.frame [span] []) tail hc
  obtain ⟨b,hb,hu⟩ := MarkedFieldOutput.through_run body [span]
    (data (context r) 0 word capacity tail) (data (context r) 0 (word++bits r) (capacity-(bits r).length) tail) [] a
    (by intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap) ht
  have h1 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      MarkedFieldOutput.tape [span] (data (context r) 0 (word++bits r) (capacity-(bits r).length) tail) []⟩ 1=
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master (word++bits r) gap (capacity-(bits r).length) action right⟩ := by
    exact ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master (word++bits r) gap (capacity-(bits r).length) action right) []
  obtain ⟨c,hcc,hv⟩ := seq_bounded_runs (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit _ _ _ b 1 .accept hu h1
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter (seq (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit)
    _ _ _ 1 c .accept h0 hv
  refine ⟨k,?_,hr⟩
  simp only [MarkedFieldOutput.volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,span,TransitionIndexSetup.span,List.length_append,List.length_map,List.length_replicate] at hb
  simp only [runtime]; omega

theorem source (r : Registers) (rest : LocalConstraints.System) :
    bits r++SystemWriter.source rest=SystemWriter.source (TableauStep.frames r.old r.next r.states r.width++rest) :=
  FrameSourceLoop.frames_source r.old r.next r.states r.width rest

def sourcePolynomial : Polynomial := Polynomial.compose FrameSourceLoop.sizePolynomial [6,3]
def cleanupSizePolynomial : Polynomial := Polynomial.add sourcePolynomial [9,13]
def polynomial : Polynomial := Polynomial.add (UnaryRegisterProgram.polynomial program)
  (Polynomial.add FrameSourceLoop.rowPolynomial
    (Polynomial.add (Polynomial.compose (UnaryBankClear.polynomial 3) cleanupSizePolynomial) [64,5]))
def workspacePolynomial : Polynomial := Polynomial.add sourcePolynomial [10,3]

theorem bounds (r : Registers) (master : BitString) (gap written limit : Nat)
    (hn : (context r).sum+master.length+gap+written+7≤limit) :
    runtime r master gap written≤polynomial.eval limit ∧ required r≤workspacePolynomial.eval limit := by
  have hwidth : r.width≤(context r).sum := by
    simp only [context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]
    omega
  have halloc : allocated r≤3*(context r).sum+9 := by
    simp only [allocated,initialFields,headBase,oldCell,nextCell,TableauRow.headBase,TableauRow.cellBase,
      context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil]
    omega
  have hrow : r.old+r.next+r.states+r.width+written≤limit := by
    simp only [context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil] at hn
    omega
  have hi : headBase r+oldCell r+nextCell r+r.width+written≤3*limit+6 := by
    simp only [headBase,oldCell,nextCell,TableauRow.headBase,TableauRow.cellBase]
    omega
  have hp := (UnaryRegisterProgram.bounds program (context r) 0 written limit rfl (by
    change (context r).sum+7+0+written≤limit; omega)).1
  have hf := FrameSourceLoop.framesRuntime_le r.old r.next r.states r.width written limit hrow
  change FrameSourceLoop.runtime (headBase r) (oldCell r) (nextCell r) r.width written≤_ at hf
  have hs := FrameSourceLoop.space_le (headBase r) (oldCell r) (nextCell r) r.width written (3*limit+6) hi
  have hl : Polynomial.eval [6,3] limit=3*limit+6 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
  have hsp : frameSpace r≤sourcePolynomial.eval limit := by
    simpa only [sourcePolynomial,Polynomial.eval_compose,hl] using hs
  have hbits : (bits r).length≤frameSpace r := by
    simp only [bits,frameSpace,FrameSourceLoop.space]; omega
  have hclean : (finalFields r).sum+(finalFields r).length+finalBase r+(written+(bits r).length)≤cleanupSizePolynomial.eval limit := by
    have he := freed_eq r
    unfold UnaryBankClear.freed at he
    simp only [cleanupSizePolynomial,Polynomial.eval_add,Polynomial.eval]
    omega
  have hc := UnaryBankClear.runtime_le (finalFields r) (finalBase r) (written+(bits r).length)
    (cleanupSizePolynomial.eval limit) hclean
  change UnaryBankClear.runtime (finalFields r) (finalBase r) (written+(bits r).length)≤
    (UnaryBankClear.polynomial 3).eval (cleanupSizePolynomial.eval limit) at hc
  constructor
  · simp only [polynomial,Polynomial.eval_add,Polynomial.eval_compose]
    have ho : Polynomial.eval [64,5] limit=5*limit+64 := by simp [Polynomial.eval,Nat.mul_comm,Nat.add_comm]
    rw [ho]
    simp only [runtime,bodyRuntime,prepareRuntime,generateRuntime,cleanupRuntime]
    omega
  · simp only [workspacePolynomial,Polynomial.eval_add,Polynomial.eval,required]
    omega

end PNP.Intuitionistic.SATArithmetic.FrameContextSource
