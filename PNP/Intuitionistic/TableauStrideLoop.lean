import PNP.Intuitionistic.TableauBaseIncrement
import PNP.Intuitionistic.TransitionStateAdvance
import PNP.Intuitionistic.TransitionHeadAdvance
import PNP.Intuitionistic.TransitionHeadGuard
import PNP.Intuitionistic.TransitionHeadReset
import PNP.TM.RepeatUntilReject

/-! Tape-controlled additions to both row bases. The state loop adds one
per running state; the head loop adds five per window cell. Only these two
modes and their fixed multipliers are compiled into finite control. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauStrideLoop

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Axis where | state | head

def scale : Axis → Nat | .state => 1 | .head => 5
def bound : Axis → Registers → Nat | .state,r => r.states | .head,r => r.width
def counter : Axis → Registers → Nat | .state,r => r.oldState | .head,r => r.head
def cost (axis : Axis) := 2*scale axis+1
def size (r : Registers) (master word : BitString) (gap : Nat) :=
  (TransitionDecodedCycle.context r).sum+master.length+gap+word.length

def progressed : Axis → Registers → Nat → Registers
  | .state,r,i => {r with old := r.old+i, next := r.next+i, oldState := r.oldState+i}
  | .head,r,i => {r with old := r.old+5*i, next := r.next+5*i, head := r.head+i}

def guardMachine : Axis → TM 160
  | .state => TransitionStateGuard.machine
  | .head => TransitionHeadGuard.machine
def guardRuntime : Axis → Registers → BitString → BitString → Nat → Nat
  | .state => TransitionStateGuard.runtime
  | .head => TransitionHeadGuard.runtime
def advanceSize : Axis → Nat | .state => 58 | .head => 61
def advanceMachine : (axis : Axis) → TM (advanceSize axis)
  | .state => TransitionStateAdvance.machine
  | .head => TransitionHeadAdvance.machine
def advanceRegister : Axis → Registers → Registers
  | .state => TransitionStateAdvance.setState
  | .head => TransitionHeadAdvance.setHead
def advanceRuntime : Axis → Registers → BitString → BitString → Nat → Nat
  | .state => TransitionStateAdvance.runtime
  | .head => TransitionHeadAdvance.runtime

def process (axis : Axis) := seq (TableauBaseIncrement.fixed (scale axis)) (advanceMachine axis)
def stepMachine (axis : Axis) := seq (guardMachine axis) (process axis)
def machine (axis : Axis) := RepeatUntilReject.machine (stepMachine axis)
def stepPolynomial (axis : Axis) : Polynomial :=
  Polynomial.add (Polynomial.compose TransitionStateGuard.polynomial [7,2])
    (Polynomial.add (TableauBaseIncrement.fixedPolynomial (scale axis))
      (Polynomial.compose TransitionStateAdvance.polynomial [2*scale axis,1]))
def polynomial (axis : Axis) : Polynomial := Polynomial.mul [1,1] (stepPolynomial axis)

theorem progressed_zero (axis : Axis) (r : Registers) : progressed axis r 0=r := by cases axis <;> cases r <;> rfl
theorem progressed_add (axis : Axis) (r : Registers) (a b : Nat) :
    progressed axis (progressed axis r a) b=progressed axis r (a+b) := by
  cases axis <;> simp only [progressed,Nat.mul_add,Nat.add_assoc]
theorem counter_progressed (axis : Axis) (r : Registers) (i : Nat) :
    counter axis (progressed axis r i)=counter axis r+i := by cases axis <;> rfl
theorem bound_progressed (axis : Axis) (r : Registers) (i : Nat) :
    bound axis (progressed axis r i)=bound axis r := by cases axis <;> rfl
theorem step_register (axis : Axis) (r : Registers) :
    advanceRegister axis (TableauBaseIncrement.shifted r (scale axis))=progressed axis r 1 := by
  cases axis <;> rfl
theorem size_progressed (axis : Axis) (r : Registers) (master word : BitString) (gap i : Nat) :
    size (progressed axis r i) master word gap=size r master word gap+cost axis*i := by
  cases axis <;> simp only [size,progressed,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil,cost,scale] <;> omega
theorem bound_le_size (axis : Axis) (r : Registers) (master word : BitString) (gap : Nat) :
    bound axis r≤size r master word gap := by
  cases axis <;> simp only [bound,size,TransitionDecodedCycle.context,List.sum_cons,List.sum_nil] <;> omega

theorem guard_run (axis : Axis) (r : Registers) (master word : BitString) (gap capacity action : Nat)
    (right : List Symbol) (hc : bound axis r+1≤capacity) :
    ∃ k, k≤guardRuntime axis r master word gap ∧
      steps (guardMachine axis) ⟨.running (guardMachine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted (if counter axis r<bound axis r then .accept else .reject),
          TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  cases axis
  · exact TransitionStateGuard.run r master word gap capacity action right hc
  · exact TransitionHeadGuard.run r master word gap capacity action right hc

theorem guardRuntime_le (axis : Axis) (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : size r master word gap≤limit) :
    guardRuntime axis r master word gap≤(Polynomial.compose TransitionStateGuard.polynomial [7,2]).eval limit := by
  have h : master.length+gap+2*(TransitionDecodedCycle.context r).sum+word.length+7≤Polynomial.eval [7,2] limit := by
    simp only [size] at hn
    simp only [Polynomial.eval]; omega
  rw [Polynomial.eval_compose]
  cases axis
  · exact TransitionStateGuard.runtime_le r master word gap _ h
  · exact TransitionHeadGuard.runtime_le r master word gap _ h

theorem advance_run (axis : Axis) (r : Registers) (master word : BitString) (gap capacity action : Nat)
    (right : List Symbol) (hc : 1≤capacity) :
    ∃ k, k≤advanceRuntime axis r master word gap ∧
      steps (advanceMachine axis) ⟨.running (advanceMachine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape (advanceRegister axis r) master word gap (capacity-1) action right⟩ := by
  cases axis
  · exact TransitionStateAdvance.run r master word gap capacity action right hc
  · exact TransitionHeadAdvance.run r master word gap capacity action right hc

theorem advanceRuntime_le (axis : Axis) (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : size r master word gap≤limit) :
    advanceRuntime axis r master word gap≤TransitionStateAdvance.polynomial.eval limit := by
  have h : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length≤limit := by unfold size at hn; omega
  cases axis
  · exact TransitionStateAdvance.runtime_le r master word gap limit h
  · exact TransitionHeadAdvance.runtime_le r master word gap limit h

theorem invalid (axis : Axis) (r : Registers) (master word : BitString) (gap capacity action limit : Nat)
    (right : List Symbol) (hc : bound axis r+1≤capacity) (hi : bound axis r≤counter axis r)
    (hn : size r master word gap≤limit) :
    ∃ k, k≤(stepPolynomial axis).eval limit ∧
      steps (stepMachine axis) ⟨.running (stepMachine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .reject,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  obtain ⟨a,ha,ht⟩ := guard_run axis r master word gap capacity action right hc
  simp only [if_neg (show ¬counter axis r<bound axis r by omega)] at ht
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject (guardMachine axis) (process axis) _ _ a ht
  have hb := guardRuntime_le axis r master word gap limit hn
  exact ⟨k,by rw [stepPolynomial,Polynomial.eval_add]; omega,hr⟩

theorem step_run (axis : Axis) (r : Registers) (master word : BitString) (gap capacity action limit : Nat)
    (right : List Symbol) (hg : counter axis r<bound axis r)
    (hc : max (bound axis r+1) (cost axis)≤capacity) (hn : size r master word gap≤limit) :
    ∃ k, k≤(stepPolynomial axis).eval limit ∧ ∃ actual,
      steps (stepMachine axis) ⟨.running (stepMachine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (progressed axis r 1) master word gap (capacity-cost axis) action right) := by
  have hcg := Nat.le_trans (Nat.le_max_left _ _) hc
  have hcc := Nat.le_trans (Nat.le_max_right _ _) hc
  have hci : 2*scale axis≤capacity := by simp only [cost] at hcc; omega
  have hca : 1≤capacity-2*scale axis := by simp only [cost] at hcc; omega
  obtain ⟨a,ha,ht⟩ := guard_run axis r master word gap capacity action right hcg
  rw [if_pos hg] at ht
  obtain ⟨b,hb,middle,hu,heq⟩ := TableauBaseIncrement.fixed_run (scale axis) r master word gap capacity action limit right hci hn
  obtain ⟨c,hc',hv⟩ := advance_run axis (TableauBaseIncrement.shifted r (scale axis)) master word gap
    (capacity-2*scale axis) action right hca
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv (advanceMachine axis) heq hv
  obtain ⟨bc,hbc,huv⟩ := seq_bounded_runs (TableauBaseIncrement.fixed (scale axis)) (advanceMachine axis) _ _ _ b c .accept hu hactual
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (guardMachine axis) (process axis) _ _ _ a bc .accept ht huv
  refine ⟨k,?_,actual,hr,?_⟩
  · have hguard := guardRuntime_le axis r master word gap limit hn
    have hadv := advanceRuntime_le axis (TableauBaseIncrement.shifted r (scale axis)) master word gap (2*scale axis+limit) (by
      change (TableauBaseIncrement.context (TableauBaseIncrement.shifted r (scale axis))).sum+master.length+gap+word.length≤_
      rw [TableauBaseIncrement.shifted_sum]
      change (TableauBaseIncrement.context r).sum+master.length+gap+word.length≤limit at hn
      omega)
    have he : Polynomial.eval [2*scale axis,1] limit=2*scale axis+limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    have hadv' : advanceRuntime axis (TableauBaseIncrement.shifted r (scale axis)) master word gap≤
        (Polynomial.compose TransitionStateAdvance.polynomial [2*scale axis,1]).eval limit := by
      simpa only [Polynomial.eval_compose,he] using hadv
    rw [stepPolynomial,Polynomial.eval_add,Polynomial.eval_add]
    omega
  · rw [step_register,show capacity-2*scale axis-1=capacity-cost axis by simp only [cost]; omega] at hphysical
    exact hphysical

theorem run (remaining : Nat) (axis : Axis) (r : Registers) (master word : BitString)
    (gap capacity action limit : Nat) (right : List Symbol)
    (hend : counter axis r+remaining=bound axis r)
    (hc : cost axis*remaining+bound axis r+1≤capacity)
    (hn : size r master word gap+cost axis*remaining≤limit) :
    ∃ k, k≤(remaining+1)*(stepPolynomial axis).eval limit ∧ ∃ actual,
      steps (machine axis) ⟨.running (machine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (progressed axis r remaining) master word gap
            (capacity-cost axis*remaining) action right) := by
  induction remaining generalizing r capacity with
  | zero =>
    obtain ⟨a,ha,ht⟩ := invalid axis r master word gap capacity action limit right (by omega) (by omega) (by omega)
    obtain ⟨k,hk,hr⟩ := RepeatUntilReject.stop (stepMachine axis) _ _ a ht
    refine ⟨k,by simpa only [Nat.zero_add,Nat.one_mul] using Nat.le_trans hk ha,
      TransitionIndexSetup.inputTape r master word gap capacity action right,hr,?_⟩
    simpa only [progressed_zero,Nat.mul_zero,Nat.sub_zero] using Tape.TapeEquiv.refl (TransitionIndexSetup.inputTape r master word gap capacity action right)
  | succ remaining ih =>
    have hcost : cost axis*(remaining+1)=cost axis*remaining+cost axis := by rw [Nat.mul_add,Nat.mul_one]
    have hvalid : counter axis r<bound axis r := by omega
    obtain ⟨a,ha,middle,ht,heq⟩ := step_run axis r master word gap capacity action limit right hvalid
      (by omega) (by omega)
    obtain ⟨b,hb,output,hu,hout⟩ := ih (progressed axis r 1) (capacity-cost axis)
      (by rw [counter_progressed,bound_progressed]; omega)
      (by rw [bound_progressed]; omega)
      (by rw [size_progressed,Nat.mul_one]; omega)
    obtain ⟨c,hcc,hgo⟩ := RepeatUntilReject.next (stepMachine axis) _ _ a ht
    change steps (machine axis) ⟨.running (machine axis).start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ c=
      ⟨.running (machine axis).start,middle⟩ at hgo
    obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv (machine axis) heq hu
    have hr : steps (machine axis) ⟨.running (machine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ (c+b)=⟨.halted .accept,actual⟩ := by
      rw [steps_add,hgo]; exact hactual
    refine ⟨c+b,?_,actual,hr,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · have he := hphysical.trans hout
      rw [progressed_add,show 1+remaining=remaining+1 by omega,
        show capacity-cost axis-cost axis*remaining=capacity-cost axis*(remaining+1) by omega] at he
      exact he

theorem run_polynomial (axis : Axis) (r : Registers) (master word : BitString)
    (gap capacity action limit : Nat) (right : List Symbol)
    (hi : counter axis r≤bound axis r)
    (hc : cost axis*(bound axis r-counter axis r)+bound axis r+1≤capacity)
    (hn : size r master word gap+cost axis*(bound axis r-counter axis r)≤limit) :
    ∃ k, k≤(polynomial axis).eval limit ∧ ∃ actual,
      steps (machine axis) ⟨.running (machine axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (progressed axis r (bound axis r-counter axis r)) master word gap
            (capacity-cost axis*(bound axis r-counter axis r)) action right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run (bound axis r-counter axis r) axis r master word gap capacity action limit right (by omega) hc hn
  have hbound := bound_le_size axis r master word gap
  have hm := Nat.mul_le_mul_right ((stepPolynomial axis).eval limit)
    (show bound axis r-counter axis r+1≤1+limit by omega)
  refine ⟨k,?_,actual,ht,heq⟩
  rw [polynomial,Polynomial.eval_mul]
  simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  omega

def resetSize : Axis → Nat | .state => 95 | .head => 122
def resetMachine : (axis : Axis) → TM (resetSize axis)
  | .state => TransitionStateReset.machine
  | .head => TransitionHeadReset.machine
def resetRuntime : Axis → Registers → BitString → BitString → Nat → Nat
  | .state => TransitionStateReset.runtime
  | .head => TransitionHeadReset.runtime
def resetPolynomial : Axis → Polynomial
  | .state => TransitionStateReset.polynomial
  | .head => TransitionHeadReset.polynomial

def complete (axis : Axis) := seq (machine axis) (resetMachine axis)
def completePolynomial (axis : Axis) : Polynomial :=
  Polynomial.compose (Polynomial.add (polynomial axis) (resetPolynomial axis)) [0,cost axis+1]
def states : TM 453 := complete .state
def heads : TM 1039 := complete .head

theorem reset_run (axis : Axis) (r : Registers) (master word : BitString)
    (gap capacity action : Nat) (right : List Symbol)
    (hh : r.head=0) (hs : r.oldState=0) (hz : r.readSymbol=0) (hc : 1≤capacity) :
    ∃ k, k≤resetRuntime axis (progressed axis r (bound axis r)) master word gap ∧
      steps (resetMachine axis) ⟨.running (resetMachine axis).start,
        TransitionIndexSetup.inputTape (progressed axis r (bound axis r)) master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape (TableauBaseIncrement.shifted r (scale axis*bound axis r))
          master word gap (capacity+bound axis r) action right⟩ := by
  cases axis with
  | state =>
    obtain ⟨k,hk,ht⟩ := TransitionStateReset.run (progressed .state r r.states) master word gap capacity action right hz hc
    refine ⟨k,hk,?_⟩
    simpa only [progressed,TransitionStateReset.result,TableauBaseIncrement.shifted,bound,scale,Nat.one_mul,hs,hz,Nat.zero_add] using ht
  | head =>
    obtain ⟨k,hk,ht⟩ := TransitionHeadReset.run (progressed .head r r.width) master word gap capacity action right hs hz hc
    refine ⟨k,hk,?_⟩
    simpa only [progressed,TransitionHeadReset.result,TableauBaseIncrement.shifted,bound,scale,hh,hs,hz,Nat.zero_add] using ht

theorem resetRuntime_le (axis : Axis) (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : size r master word gap≤limit) :
    resetRuntime axis r master word gap≤(resetPolynomial axis).eval limit := by
  have h : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length≤limit := by unfold size at hn; omega
  cases axis
  · exact TransitionStateReset.runtime_le r master word gap limit h
  · exact TransitionHeadReset.runtime_le r master word gap limit h

theorem complete_run (axis : Axis) (r : Registers) (master word : BitString)
    (gap capacity action limit : Nat) (right : List Symbol)
    (hh : r.head=0) (hs : r.oldState=0) (hz : r.readSymbol=0)
    (hc : (cost axis+1)*bound axis r+1≤capacity) (hn : size r master word gap≤limit) :
    ∃ k, k≤(completePolynomial axis).eval limit ∧ ∃ actual,
      steps (complete axis) ⟨.running (complete axis).start,
        TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionIndexSetup.inputTape (TableauBaseIncrement.shifted r (scale axis*bound axis r)) master word gap
            (capacity-2*(scale axis*bound axis r)) action right) := by
  have hzcount : counter axis r=0 := by cases axis <;> assumption
  have hbnd := bound_le_size axis r master word gap
  have hm := Nat.mul_le_mul_left (cost axis) (show bound axis r≤limit by omega)
  have hsize : size r master word gap+cost axis*bound axis r≤(cost axis+1)*limit := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hcapacity : cost axis*bound axis r+bound axis r+1≤capacity := by
    simpa only [Nat.add_mul,Nat.one_mul] using hc
  obtain ⟨a,ha,middle,ht,heq⟩ := run_polynomial axis r master word gap capacity action ((cost axis+1)*limit) right
    (by omega) (by simpa only [hzcount,Nat.sub_zero] using hcapacity)
    (by simpa only [hzcount,Nat.sub_zero] using hsize)
  simp only [hzcount,Nat.sub_zero] at ht heq
  obtain ⟨b,hb,hu⟩ := reset_run axis r master word gap (capacity-cost axis*bound axis r) action right hh hs hz (by omega)
  have hreset := resetRuntime_le axis (progressed axis r (bound axis r)) master word gap ((cost axis+1)*limit)
    (by rw [size_progressed]; exact hsize)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv (resetMachine axis) heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (machine axis) (resetMachine axis) _ _ _ a b .accept ht hactual
  refine ⟨k,?_,actual,hr,?_⟩
  · have he : Polynomial.eval [0,cost axis+1] limit=(cost axis+1)*limit := by
      simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_comm]
    rw [completePolynomial,Polynomial.eval_compose,he,Polynomial.eval_add]; omega
  · have he : capacity-cost axis*bound axis r+bound axis r=capacity-2*(scale axis*bound axis r) := by
      simp only [cost,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hcapacity ⊢
      omega
    rw [he] at hphysical
    exact hphysical

end PNP.Intuitionistic.SATArithmetic.TableauStrideLoop
