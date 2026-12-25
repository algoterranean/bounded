import PNP.TM.RemoteAdd
import PNP.TM.FramedReset

/-! Load the outer source into the inner destination through an unchanged
middle register. The 41-state machine resets the destination and executes
the actual remote addition loop. It ends at the middle anchor, ready for
the two-register guard writer. No value is supplied to finite control. -/

namespace PNP.TM.RemoteLoad

open PNP.Strings FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def resetTail : TM 16 := seq FramedReset.machine outward
def innerReset : TM 18 := seq inward resetTail
def resetExit : TM 20 := seq innerReset outward
def resetAll : TM 22 := seq inward resetExit
def machine : TM 41 := seq resetAll RemoteAdd.machine

theorem inner_reset (middle old : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ FramedReset.runtime old word.length + 2 * middle + 4 ∧
      steps innerReset
        ⟨.running innerReset.start, FramedFor.inputTape middle old word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle 0 word (spare + old + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedReset.run old word spare (innerFrame middle leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedReset.machine outward _ _ _ a (middle + 2) .accept ht
    (outward_run middle 0 word (spare + old + 1) leftFrame rightFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward resetTail _ _ _ (middle + 2) b .accept
    (inward_run middle old word (spare + 1) leftFrame rightFrame) hu
  exact ⟨k, by omega, hr⟩

theorem reset_all (count middle old : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ FramedReset.runtime old word.length + 2 * middle + 2 * count + 8 ∧
      steps resetAll
        ⟨.running resetAll.start, RemoteAdd.inputTape count middle old word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape count middle 0 word (spare + old + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := inner_reset middle old word spare (innerFrame count leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs innerReset outward _ _ _ a (count + 2) .accept ht
    (RemoteAdd.outward_run count middle 0 word (spare + old + 1) leftFrame rightFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward resetExit _ _ _ (count + 2) b .accept
    (RemoteAdd.inward_run count middle old word (spare + 1) leftFrame rightFrame) hu
  exact ⟨k, by omega, hr⟩

def runtime (count middle old written : Nat) : Nat :=
  FramedReset.runtime old written + 2 * middle + 2 * count + 8 + RemoteAdd.runtime count middle 0 written

theorem run (count middle old : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count middle old word.length ∧
      steps machine
        ⟨.running machine.start, RemoteAdd.inputTape count middle old word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle count word (spare + old + 1) (innerFrame count leftFrame) rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := reset_all count middle old word (count + spare) leftFrame rightFrame
  have hcapacity : count + spare + old + 1 = count + (spare + old) + 1 := by omega
  rw [hcapacity] at ht
  obtain ⟨b, hb, hu⟩ := RemoteAdd.run count middle 0 word (spare + old) leftFrame rightFrame
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs resetAll RemoteAdd.machine _ _ _ a b .accept ht hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.zero_add] using hr

def polynomial : Polynomial := [13, 30, 8]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 8 * n * n + 30 * n + 13 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count middle old written n : Nat) (h : count + middle + old + written ≤ n) :
    runtime count middle old written ≤ polynomial.eval n := by
  have hr := FramedReset.runtime_le old written n (by omega)
  have ha := RemoteAdd.runtime_le count middle 0 written n (by omega)
  rw [FramedReset.polynomial_eval] at hr
  rw [RemoteAdd.polynomial_eval] at ha
  rw [runtime, polynomial_eval]
  simp only [Nat.mul_assoc] at hr ha ⊢
  omega

theorem run_blank_tail (count middle old : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ runtime count middle old word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape count middle old word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (FramedFor.inputTape middle count word 0 (innerFrame count leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run count middle old word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail count middle old word (count + 0 + 1) leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ _ _)⟩

end PNP.TM.RemoteLoad
