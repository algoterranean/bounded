import PNP.TM.FramedSubtract
import PNP.TM.RemoteSubtract

/-! Restore the original index after writing before+1+after literals. The
source counts remain intact in the two fields to its left. Every decrement
and navigation executes on tape; freed index cells become trailing blanks. -/

namespace PNP.Intuitionistic.SATArithmetic.PatternRestore

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def finish : TM 22 := seq RemoteSubtract.machine outward
def backBefore : TM 24 := seq outward finish
def backAfter : TM 26 := seq outward backBefore
def decrement : TM 37 := seq FramedDecrement.machine backAfter
def subtract : TM 53 := seq FramedSubtract.machine decrement
def machine : TM 55 := seq outward subtract

def runtime (before after base written : Nat) : Nat :=
  FramedSubtract.runtime after (base + before + 1) written + RemoteSubtract.runtime before after base written +
    2 * base + 4 * before + 2 * after + 4 * written + 17

theorem run (before after base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime before after base word.length ∧
      steps machine ⟨.running machine.start, layout (base + before + 1 + after) word (spare + 1)
        (innerFrame after (innerFrame before left)) right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape before after base word (spare + before + after + 2) left right⟩ := by
  let frame := innerFrame before left
  obtain ⟨a, ha, ht⟩ := RemoteSubtract.run before after base word (spare + after + 1) left right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs RemoteSubtract.machine outward _ _ _ a (before + 2) .accept ht
    (RemoteAdd.outward_run before after base word (spare + after + 1 + before + 1) left right)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs outward finish _ _ _ (before + 2) b .accept
    (RemoteAdd.outward_run before after (base + before) word (spare + after + 2) left right) hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs outward backBefore _ _ _ (after + 2) c .accept
    (outward_run after (base + before) word (spare + after + 2) frame right) hv
  have hdec := FramedDecrement.run_succ (base + before) word (spare + after) (innerFrame after frame) right
  obtain ⟨e, he, hx⟩ := seq_bounded_runs FramedDecrement.machine backAfter _ _ _
    (2 * (base + before) + 4 * word.length + 9) d .accept hdec hw
  obtain ⟨f, hf, hfRun⟩ := FramedSubtract.run after (base + before + 1) word spare frame right
  obtain ⟨g, hg, hgRun⟩ := seq_bounded_runs FramedSubtract.machine decrement _ _ _ f e .accept hfRun hx
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs outward subtract _ _ _ (after + 2) g .accept
    (outward_run after (base + before + 1 + after) word (spare + 1) frame right) hgRun
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def polynomial : Polynomial := Polynomial.add
  (Polynomial.compose FramedSubtract.polynomial [1, 1]) (Polynomial.add RemoteSubtract.polynomial [17, 4])

theorem runtime_le (before after base written n : Nat) (h : before + after + base + written ≤ n) :
    runtime before after base written ≤ polynomial.eval n := by
  have hs := FramedSubtract.runtime_le after (base + before + 1) written (n + 1) (by omega)
  have hr := RemoteSubtract.runtime_le before after base written n h
  have hp : Polynomial.eval [1, 1] n = n + 1 := by simp [Polynomial.eval, Nat.add_comm]
  have hl : Polynomial.eval [17, 4] n = 4 * n + 17 := by simp [Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval_add, hp, hl, runtime]
  omega

end PNP.Intuitionistic.SATArithmetic.PatternRestore
