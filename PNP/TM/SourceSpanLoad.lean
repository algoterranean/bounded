import PNP.TM.SourceSpanAdd
import PNP.TM.RemoteLoad

/-! Load a source through unread binary data and a preserved selector. The
49-state machine performs reset, physical navigation and counted addition;
the final cursor is the source terminator mark before the unread data. -/

namespace PNP.TM.SourceSpanLoad

open PNP.Strings FramedOutput FramedSourceLoop SourceSpanAdd RemoteUnaryAppend PNP.Complexity

def innerTail : TM 20 := seq RemoteLoad.innerReset BinarySpan.outward
def innerReset : TM 22 := seq BinarySpan.inward innerTail
def outerTail : TM 24 := seq innerReset outward
def resetAll : TM 26 := seq inward outerTail
def machine : TM 49 := seq resetAll SourceSpanAdd.machine

theorem inner_reset (unread : BitString) (selector old : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ FramedReset.runtime old word.length + 2 * selector + 2 * unread.length + 8 ∧
      steps innerReset ⟨.running innerReset.start, workspace unread selector old word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, workspace unread selector 0 word (spare + old + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := RemoteLoad.inner_reset selector old word spare (BinarySpan.frame unread leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs RemoteLoad.innerReset BinarySpan.outward _ _ _ a (unread.length + 2) .accept ht
    (BinarySpan.outward_run unread (RemoteAdd.suffix selector [] 0 (RemoteAdd.suffix 0 word (spare + old + 1) rightFrame)) leftFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward innerTail _ _ _ (unread.length + 2) b .accept
    (BinarySpan.inward_run unread (RemoteAdd.suffix selector [] 0 (RemoteAdd.suffix old word (spare + 1) rightFrame)) leftFrame) hu
  exact ⟨k, by omega, hr⟩

theorem reset_all (count : Nat) (unread : BitString) (selector old : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ FramedReset.runtime old word.length + 2 * selector + 2 * unread.length + 2 * count + 12 ∧
      steps resetAll ⟨.running resetAll.start, SourceSpanAdd.inputTape count unread selector old word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, SourceSpanAdd.inputTape count unread selector 0 word (spare + old + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := inner_reset unread selector old word spare (innerFrame count leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs innerReset outward _ _ _ a (count + 2) .accept ht
    (FramedSourceLoop.outward_run count (suffix unread selector 0 word (spare + old + 1) rightFrame) leftFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward outerTail _ _ _ (count + 2) b .accept
    (FramedSourceLoop.inward_run count (suffix unread selector old word (spare + 1) rightFrame) leftFrame) hu
  exact ⟨k, by omega, hr⟩

def runtime (count remaining selector old written : Nat) : Nat :=
  FramedReset.runtime old written + 2 * selector + 2 * remaining + 2 * count + 12 +
    SourceSpanAdd.runtime count remaining selector 0 written

theorem run (count : Nat) (unread : BitString) (selector old : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count unread.length selector old word.length ∧
      steps machine ⟨.running machine.start, SourceSpanAdd.inputTape count unread selector old word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, workspace unread selector count word (spare + old + 1) (innerFrame count leftFrame) rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := reset_all count unread selector old word (count + spare) leftFrame rightFrame
  have hc : count + spare + old + 1 = count + (spare + old) + 1 := by omega
  rw [hc] at ht
  obtain ⟨b, hb, hu⟩ := SourceSpanAdd.run count unread selector 0 word (spare + old) leftFrame rightFrame
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs resetAll SourceSpanAdd.machine _ _ _ a b .accept ht hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.zero_add] using hr

def polynomial : Polynomial := [17, 34, 8]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 8 * n * n + 34 * n + 17 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count remaining selector old written n : Nat)
    (h : count + remaining + selector + old + written ≤ n) : runtime count remaining selector old written ≤ polynomial.eval n := by
  have hr := FramedReset.runtime_le old written n (by omega)
  have ha := SourceSpanAdd.runtime_le count remaining selector 0 written n (by omega)
  rw [FramedReset.polynomial_eval] at hr
  rw [SourceSpanAdd.polynomial_eval] at ha
  rw [runtime, polynomial_eval]
  simp only [Nat.mul_assoc] at hr ha ⊢
  omega

end PNP.TM.SourceSpanLoad
