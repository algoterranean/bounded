import PNP.Intuitionistic.TransitionHaltSource
import PNP.TM.UnaryBankIncrement

/-! Increment both retained tableau row bases by one, preserving the complete
master, all remaining context fields, output, and persistent action counter.
This is the physical body for advancing the bases by a tape-stored row width. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauBaseIncrement

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open UnaryFieldOutput

def context := TransitionDecodedCycle.context
def middle (r : Registers) := {r with old := r.old+1}
def result (r : Registers) := {r with old := r.old+1, next := r.next+1}
def suffix (r : Registers) := [r.states,r.width,r.head,r.oldState,r.readSymbol]
def first : TM 68 := UnaryBankIncrement.machine 6
def second : TM 65 := through (UnaryBankIncrement.machine 5) 1
def body : TM 133 := seq first second
def machine : TM 139 := seq TransitionActionAdvance.enter
  (seq (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit)
def bodyRuntime (r : Registers) (written : Nat) :=
  UnaryBankIncrement.runtime r.old (r.next::suffix r) 0 written+
    UnaryBankIncrement.runtime r.next (suffix r) 0 written+2*(r.old+1)+4

def runtime (r : Registers) (master : BitString) (gap written : Nat) :=
  bodyRuntime r written+2*(master.length+gap)+6

theorem body_run (r : Registers) (word : BitString) (capacity : Nat) (left right : List Symbol)
    (hc : 2≤capacity) :
    ∃ k, k≤bodyRuntime r word.length ∧
      steps body ⟨.running body.start,tape (context r) 0 word capacity left right⟩ k=
        ⟨.halted .accept,tape (context (result r)) 0 word (capacity-2) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := UnaryBankIncrement.run r.old (r.next::suffix r) 0 word (capacity-1) left right
  rw [show capacity-1+1=capacity by omega] at ht
  obtain ⟨b,hb,hu⟩ := UnaryBankIncrement.run r.next (suffix r) 0 word (capacity-2) (frame [r.old+1] left) right
  rw [show capacity-2+1=capacity-1 by omega] at hu
  obtain ⟨c,hcc,hv⟩ := through_transform_run (UnaryBankIncrement.machine 5) [r.old+1] (r.next::suffix r) ((r.next+1)::suffix r)
    0 0 word word (capacity-1) (capacity-2) left right b hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs first second _ _ _ a c .accept ht hv
  refine ⟨k,?_,hr⟩
  simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at hcc
  simp only [bodyRuntime]; omega

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : 2≤capacity) :
    ∃ k, k≤runtime r master gap word.length ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape (result r) master word gap (capacity-2) action right⟩ := by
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
    (data (context r) 0 word capacity tail) (data (context (result r)) 0 word (capacity-2) tail) [] a
    (by intro f hf; have he := List.mem_singleton.mp hf; subst f; exact TransitionIndexSetup.span_clean master gap) ht
  have h1 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      MarkedFieldOutput.tape [span] (data (context (result r)) 0 word (capacity-2) tail) []⟩ 1=
      ⟨.halted .accept,TransitionIndexSetup.inputTape (result r) master word gap (capacity-2) action right⟩ := by
    exact ThreeIndexSetup.exit_run (TransitionIndexSetup.source (result r) master word gap (capacity-2) action right) []
  obtain ⟨c,hcc,hv⟩ := seq_bounded_runs (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit _ _ _ b 1 .accept hu h1
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter (seq (MarkedFieldOutput.through body 1) ThreeIndexSetup.exit)
    _ _ _ 1 c .accept h0 hv
  refine ⟨k,?_,hr⟩
  simp only [MarkedFieldOutput.volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,span,TransitionIndexSetup.span,List.length_append,List.length_map,List.length_replicate] at hb
  simp only [runtime]; omega

def polynomial : Polynomial := [86,8]
theorem runtime_le (r : Registers) (master : BitString) (gap written limit : Nat)
    (hn : (context r).sum+master.length+gap+written≤limit) :
    runtime r master gap written≤polynomial.eval limit := by
  simp only [context,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil] at hn
  simp only [runtime,bodyRuntime,UnaryBankIncrement.runtime,suffix,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,polynomial,Polynomial.eval]
  omega

/-- This count is a compile-time constant, used below only for two and five
increments. Iteration by an input-dependent width still needs a tape loop. -/
def fixed (count : Nat) := Repeat.machine machine count
def shifted (r : Registers) (count : Nat) := {r with old := r.old+count, next := r.next+count}
def fixedPolynomial (count : Nat) : Polynomial :=
  Polynomial.add (Polynomial.scalarMul count (Polynomial.compose polynomial [2*count,1])) [1]
def twice : TM 279 := fixed 2
def five : TM 696 := fixed 5

theorem shifted_zero (r : Registers) : shifted r 0=r := by cases r; rfl
theorem shifted_step (r : Registers) (count : Nat) : result (shifted r count)=shifted r (count+1) := by
  simp only [result,shifted,Nat.add_assoc]
theorem shifted_sum (r : Registers) (count : Nat) : (context (shifted r count)).sum=(context r).sum+2*count := by
  simp only [context,TransitionDecodedCycle.context,shifted,List.sum_cons,List.sum_nil]
  omega

theorem fixed_run (count : Nat) (r : Registers) (master word : BitString)
    (gap capacity action limit : Nat) (right : List Symbol)
    (hc : 2*count≤capacity) (hn : (context r).sum+master.length+gap+word.length≤limit) :
    ∃ k, k≤(fixedPolynomial count).eval limit ∧ ∃ actual,
      steps (fixed count) ⟨.running (fixed count).start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (shifted r count) master word gap (capacity-2*count) action right) := by
  let tapes := fun i => TransitionIndexSetup.inputTape (shifted r i) master word gap (capacity-2*i) action right
  obtain ⟨k,hk,actual,ht,heq⟩ := Repeat.bounded_runs_equiv machine count 0 tapes (polynomial.eval (2*count+limit)) (by
    intro i _ hi
    have hcap : 2≤capacity-2*i := by omega
    obtain ⟨a,ha,hu⟩ := run (shifted r i) master word gap (capacity-2*i) action right hcap
    have hb := runtime_le (shifted r i) master gap word.length (2*count+limit) (by rw [shifted_sum]; omega)
    rw [shifted_step,show capacity-2*i-2=capacity-2*(i+1) by omega] at hu
    exact ⟨a,Nat.le_trans ha hb,tapes (i+1),hu,Tape.TapeEquiv.refl _⟩)
  refine ⟨k,?_,actual,?_,?_⟩
  · simpa only [fixedPolynomial,Polynomial.eval_add,Polynomial.eval_scalarMul,Polynomial.eval_compose,
      Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using hk
  · simpa only [tapes,shifted_zero,Nat.mul_zero,Nat.sub_zero] using ht
  · simpa only [tapes,Nat.zero_add] using heq

end PNP.Intuitionistic.SATArithmetic.TableauBaseIncrement
