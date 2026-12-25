import PNP.Intuitionistic.TransitionStateAdvance
import PNP.Intuitionistic.TransitionSymbolRegister
import PNP.TM.FramedZeroSwap

/-! Reset oldState when readSymbol is zero. Swap the state value into the
empty symbol field, then reuse the proved symbol reset. This preserves the
master, output, action and exterior frame, reclaiming every old-state cell. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionStateReset

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open SegmentScan MarkedFieldOutput
open TransitionStateAdvance (preceding payload)

def swapped (r : Registers) := {r with oldState := 0,readSymbol := r.oldState}
def result (r : Registers) := {r with oldState := 0,readSymbol := 0}
def core : TM 29 := through FramedZeroSwap.machine 6
def tail : TM 30 := seq core ThreeIndexSetup.exit
def swap : TM 31 := seq TransitionActionAdvance.enter tail
def machine : TM 95 := seq swap TransitionSymbolRegister.reset
def swapRuntime (r : Registers) (master : BitString) (gap : Nat) :=
  2*r.oldState+2*volume (preceding r master gap)+29

theorem swap_run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hs : r.readSymbol=0) :
    ∃ k, k ≤ swapRuntime r master gap ∧
      steps swap ⟨.running swap.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape (swapped r) master word gap capacity action right⟩ := by
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hsource⟩ := hn
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1 =
      ⟨.halted .accept,tape (preceding r master gap) (payload r word capacity action right) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,TransitionStateAdvance.data_eq,hsource] using
      TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,ht⟩ := FramedZeroSwap.run r.oldState [] 0 (frame (preceding r master gap) [])
    (RemoteAdd.suffix 0 word capacity (TransitionIndexSetup.persistent action right))
  have ht' : steps FramedZeroSwap.machine ⟨.running FramedZeroSwap.machine.start,
      FramedSourceLoop.marked (payload r word capacity action right) (frame (preceding r master gap) [])⟩ a =
      ⟨.halted .accept,FramedSourceLoop.marked (payload (swapped r) word capacity action right) (frame (preceding r master gap) [])⟩ := by
    simpa only [payload,swapped,hs,UnaryFieldOutput.data,RemoteAdd.suffix,FramedFor.inputTape,
      FramedSourceLoop.marked,List.map_nil,List.replicate_zero,List.nil_append] using ht
  obtain ⟨b,hb,h1⟩ := through_run FramedZeroSwap.machine (preceding r master gap)
    (payload r word capacity action right) (payload (swapped r) word capacity action right) [] a
    (TransitionStateAdvance.preceding_clean r master gap) ht'
  rw [TransitionStateAdvance.preceding_length] at h1
  have hpre : preceding r master gap=preceding (swapped r) master gap := rfl
  have h2 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (preceding r master gap) (payload (swapped r) word capacity action right) []⟩ 1 =
      ⟨.halted .accept,TransitionIndexSetup.inputTape (swapped r) master word gap capacity action right⟩ := by
    simpa only [hpre,tape,TransitionStateAdvance.data_eq,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source (swapped r) master word gap capacity action right) []
  obtain ⟨c,hcc,h12⟩ := seq_bounded_runs core ThreeIndexSetup.exit _ _ _ b 1 .accept h1 h2
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter tail _ _ _ 1 c .accept h0 h12
  refine ⟨k,?_,hr⟩
  rw [TransitionStateAdvance.preceding_length] at hb
  simp only [swapRuntime]
  omega

def runtime (r : Registers) (master word : BitString) (gap : Nat) :=
  swapRuntime r master gap+TransitionSymbolRegister.resetRuntime (swapped r) master word gap

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hs : r.readSymbol=0) (hc : 1≤capacity) :
    ∃ k, k ≤ runtime r master word gap ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,TransitionIndexSetup.inputTape (result r) master word gap (capacity+r.oldState) action right⟩ := by
  obtain ⟨a,ha,ht⟩ := swap_run r master word gap capacity action right hs
  obtain ⟨b,hb,hu⟩ := TransitionSymbolRegister.reset_run (swapped r) master word gap capacity action right hc
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs swap TransitionSymbolRegister.reset _ _ _ a b .accept ht hu
  exact ⟨k,by simp only [runtime]; omega,hr⟩

def polynomial : Polynomial := Polynomial.add [29,2] TransitionSymbolRegister.resetPolynomial

theorem runtime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length ≤ limit) :
    runtime r master word gap ≤ polynomial.eval limit := by
  rw [TransitionIndexSetup.context_eq,List.sum_append_nat] at hn
  simp only [List.sum_cons,List.sum_nil] at hn
  have hreset := TransitionSymbolRegister.resetRuntime_le (swapped r) master word gap limit (by
    have he : (TransitionSymbolRegister.firstSix (swapped r)).sum=(TransitionIndexSetup.firstFive r).sum := by
      simp only [TransitionSymbolRegister.firstSix,swapped,TransitionIndexSetup.firstFive,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [he]
    change master.length+gap+(TransitionIndexSetup.firstFive r).sum+r.oldState+word.length ≤ limit
    omega)
  have hlin : Polynomial.eval [29,2] limit=29+2*limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm]
  rw [polynomial,Polynomial.eval_add,hlin]
  simp only [runtime,swapRuntime,TransitionStateAdvance.preceding_volume]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionStateReset
