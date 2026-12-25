import PNP.TM.BinarySpan
import PNP.TM.RemoteAdd

/-! Add an outer source into a destination through both unread binary source
and a preserved selector. The twenty-three-state transition table does not
depend on the source word, count, selector, destination or output. -/

namespace PNP.TM.SourceSpanAdd

open PNP.Strings SegmentScan FramedOutput FramedSourceLoop RemoteUnaryAppend Tape PNP.Complexity

def suffix (unread : BitString) (selector index : Nat) (word : BitString) (capacity : Nat)
    (rightFrame : List Symbol) : List Symbol :=
  unread.map bitToSymbol ++ .mark :: RemoteAdd.suffix selector [] 0 (RemoteAdd.suffix index word capacity rightFrame)

def workspace (unread : BitString) (selector index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape := marked (suffix unread selector index word capacity rightFrame) leftFrame

def inputTape (count : Nat) (unread : BitString) (selector index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  FramedSourceLoop.inputTape count (suffix unread selector index word capacity rightFrame) leftFrame

def body : TM 18 := seq BinarySpan.inward (seq RemoteAdd.body BinarySpan.outward)
def machine : TM 23 := FramedFor.controller body

theorem body_run (unread : BitString) (selector index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * unread.length + 2 * selector + 2 * index + 2 * word.length + 17 ∧
      steps body ⟨.running body.start, workspace unread selector index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, workspace unread selector (index + 1) word (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := RemoteAdd.body_run selector index word spare (BinarySpan.frame unread leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs RemoteAdd.body BinarySpan.outward _ _ _ a (unread.length + 2) .accept ht
    (BinarySpan.outward_run unread (RemoteAdd.suffix selector [] 0 (RemoteAdd.suffix (index + 1) word (spare + 1) rightFrame)) leftFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward (seq RemoteAdd.body BinarySpan.outward)
    _ _ _ (unread.length + 2) b .accept
    (BinarySpan.inward_run unread (RemoteAdd.suffix selector [] 0 (RemoteAdd.suffix index word (spare + 2) rightFrame)) leftFrame) hu
  exact ⟨k, by omega, hr⟩

def runtime (count remaining selector index written : Nat) : Nat :=
  count * (2 * remaining + 2 * selector + 2 * index + 4 * count + 2 * written + 21) + 2

theorem run (count : Nat) (unread : BitString) (selector index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count unread.length selector index word.length ∧
      steps machine ⟨.running machine.start, inputTape count unread selector index word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, workspace unread selector (index + count) word (spare + 1) (innerFrame count leftFrame) rightFrame⟩ := by
  let data := fun i => suffix unread selector (index + i) word (count - i + spare + 1) rightFrame
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run body data count
    (2 * unread.length + 2 * selector + 2 * (index + count) + 2 * word.length + 17) leftFrame (by
      intro i hi frame
      obtain ⟨j, hj, hr⟩ := body_run unread selector (index + i) word (count - (i + 1) + spare) frame rightFrame
      refine ⟨j, by omega, ?_⟩
      have hc : count - i + spare + 1 = count - (i + 1) + spare + 2 := by omega
      simp only [data]
      rw [hc]
      simpa only [workspace, Nat.add_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : (2 * unread.length + 2 * selector + 2 * (index + count) + 2 * word.length + 17) + 2 * count + 4 =
        2 * unread.length + 2 * selector + 2 * index + 4 * count + 2 * word.length + 21 := by omega
    simpa only [runtime, he] using hk
  · simpa only [data, Nat.sub_zero, Nat.sub_self, Nat.zero_add, Nat.add_zero] using ht

def polynomial : Polynomial := [2, 21, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 21 * n + 2 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count remaining selector index written n : Nat)
    (h : count + remaining + selector + index + written ≤ n) : runtime count remaining selector index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * remaining + 2 * selector + 2 * index + 4 * count + 2 * written + 21 ≤ 4 * n + 21 by omega)
  have he : n * (4 * n + 21) = 4 * n * n + 21 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

end PNP.TM.SourceSpanAdd
