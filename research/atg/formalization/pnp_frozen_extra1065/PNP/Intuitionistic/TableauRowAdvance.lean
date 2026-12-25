import PNP.Intuitionistic.TableauStrideLoop
import PNP.Complexity.TableauHistory

/-! Advance both retained row bases by exactly the frozen tableau row width.
State/head loop bounds are tape data; the complete machine is fixed. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauRowAdvance

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open TableauStrideLoop (size)

def stride (r : Registers) := TableauHistory.rowWidth r.states r.width
def afterStates (r : Registers) := TableauBaseIncrement.shifted r r.states
def afterHeads (r : Registers) := TableauBaseIncrement.shifted (afterStates r) (5*r.width)
def result (r : Registers) := TableauBaseIncrement.shifted r (stride r)
def required (r : Registers) := 4*r.states+12*r.width+5

def tail : TM 1318 := seq TableauStrideLoop.heads TableauBaseIncrement.twice
def machine : TM 1771 := seq TableauStrideLoop.states tail

def polynomial : Polynomial := Polynomial.add (TableauStrideLoop.completePolynomial .state)
  (Polynomial.add (Polynomial.compose (TableauStrideLoop.completePolynomial .head) [0,3])
    (Polynomial.compose (TableauBaseIncrement.fixedPolynomial 2) [0,13]))
def workspacePolynomial : Polynomial := [5,12]

theorem size_shifted (r : Registers) (master word : BitString) (gap count : Nat) :
    size (TableauBaseIncrement.shifted r count) master word gap=size r master word gap+2*count := by
  change (TableauBaseIncrement.context (TableauBaseIncrement.shifted r count)).sum+_+_+_=_
  rw [TableauBaseIncrement.shifted_sum]
  simp only [size,TableauBaseIncrement.context]; omega

theorem result_eq (r : Registers) : TableauBaseIncrement.shifted (afterHeads r) 2=result r := by
  simp only [TableauBaseIncrement.shifted,afterHeads,afterStates,result,stride,TableauHistory.rowWidth]
  congr 1 <;> omega

theorem result_bases (r : Registers) :
    (result r).old=TableauRow.endBase r.old r.states r.width ∧
      (result r).next=TableauRow.endBase r.next r.states r.width := by
  simp only [result,stride,TableauBaseIncrement.shifted,TableauHistory.rowWidth,TableauRow.endBase]
  constructor <;> omega

theorem consumed_le_required (r : Registers) : 2*stride r+1≤required r := by
  simp only [stride,TableauHistory.rowWidth,required]; omega

theorem required_bound (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : size r master word gap≤limit) : required r≤workspacePolynomial.eval limit := by
  simp only [size,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil] at hn
  simp only [required,workspacePolynomial,Polynomial.eval]; omega

theorem run (r : Registers) (master word : BitString) (gap capacity action limit : Nat) (right : List Symbol)
    (hh : r.head=0) (hs : r.oldState=0) (hz : r.readSymbol=0)
    (hc : required r≤capacity) (hn : size r master word gap≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (result r) master word gap (capacity-2*stride r) action right) := by
  have hstates : r.states≤limit := Nat.le_trans (TableauStrideLoop.bound_le_size .state r master word gap) hn
  have hwidth : r.width≤limit := Nat.le_trans (TableauStrideLoop.bound_le_size .head r master word gap) hn
  have hc1 : 4*r.states+1≤capacity := by simp only [required] at hc; omega
  have hc2 : 12*r.width+1≤capacity-2*r.states := by simp only [required] at hc; omega
  have hc3 : 4≤capacity-2*r.states-2*(5*r.width) := by simp only [required] at hc; omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TableauStrideLoop.complete_run .state r master word gap capacity action limit right hh hs hz hc1 hn
  simp only [TableauStrideLoop.scale,TableauStrideLoop.bound,Nat.one_mul] at heq
  change Tape.TapeEquiv middle (TransitionIndexSetup.inputTape (afterStates r) master word gap (capacity-2*r.states) action right) at heq
  obtain ⟨b,hb,next,hu,hnext⟩ := TableauStrideLoop.complete_run .head (afterStates r) master word gap (capacity-2*r.states)
    action (3*limit) right hh hs hz hc2 (by rw [afterStates,size_shifted]; omega)
  change Tape.TapeEquiv next (TransitionIndexSetup.inputTape (afterHeads r) master word gap
    (capacity-2*r.states-2*(5*r.width)) action right) at hnext
  obtain ⟨c,hcc,output,hv,hout⟩ := TableauBaseIncrement.fixed_run 2 (afterHeads r) master word gap
    (capacity-2*r.states-2*(5*r.width)) action (13*limit) right hc3 (by
      change size (afterHeads r) master word gap≤13*limit
      rw [afterHeads,size_shifted,afterStates,size_shifted]; omega)
  obtain ⟨actual2,hactual2,hphysical2⟩ := run_of_tapeEquiv TableauBaseIncrement.twice hnext hv
  obtain ⟨bc,hbc,huv⟩ := seq_bounded_runs TableauStrideLoop.heads TableauBaseIncrement.twice _ _ _ b c .accept hu hactual2
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv tail heq huv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TableauStrideLoop.states tail _ _ _ a bc .accept ht hactual
  refine ⟨k,?_,actual,hr,?_⟩
  · have he3 : Polynomial.eval [0,3] limit=3*limit := by simp [Polynomial.eval,Nat.mul_comm]
    have he13 : Polynomial.eval [0,13] limit=13*limit := by simp [Polynomial.eval,Nat.mul_comm]
    simp only [polynomial,Polynomial.eval_add,Polynomial.eval_compose,he3,he13]
    omega
  · have he := hphysical.trans (hphysical2.trans hout)
    rw [result_eq] at he
    have hcap : capacity-2*r.states-2*(5*r.width)-2*2=capacity-2*stride r := by
      simp only [stride,TableauHistory.rowWidth]; omega
    rw [hcap] at he
    exact he

end PNP.Intuitionistic.SATArithmetic.TableauRowAdvance
