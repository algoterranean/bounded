import PNP.Intuitionistic.SystemWriter

/-! Append the frozen final SAT marker from the completed source-system
cursor, preserving its terminal flag, padding, registers and exterior frames. -/

namespace PNP.Intuitionistic.SATArithmetic.SystemFinish

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def mark : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one => ⟨.halted .accept, .mark, .stay⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def unmark : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, .one, .stay⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def writeTail : TM 12 := seq (pair true true) outward
def write : TM 14 := seq inward writeTail
def workTail : TM 16 := seq write BinarySpan.outward
def work : TM 18 := seq BinarySpan.inward workTail
def tail : TM 19 := seq work unmark
def machine : TM 20 := seq mark tail

def runtime (remaining base written : Nat) : Nat := 2 * remaining + 4 * base + 4 * written + 22

theorem run (unread : BitString) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime unread.length base word.length ∧
      steps machine ⟨.running machine.start, StreamGuard.cursor (true :: unread) 0 base word (spare + 2) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor (true :: unread) 0 base (word ++ [true, true]) spare left right⟩ := by
  let frame := BinarySpan.frame unread left
  obtain ⟨a, ha, ht⟩ := pair_run true true base word spare (innerFrame 0 frame) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs (pair true true) outward _ _ _ a 2 .accept ht
    (outward_run 0 base (word ++ [true, true]) spare frame right)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs inward writeTail _ _ _ 2 b .accept
    (inward_run 0 base word (spare + 2) frame right) hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs write BinarySpan.outward _ _ _ c (unread.length + 2) .accept hv
    (BinarySpan.outward_run unread (StreamGuard.registers 0 base (word ++ [true, true]) spare right) left)
  obtain ⟨e, he, hx⟩ := seq_bounded_runs BinarySpan.inward workTail _ _ _ (unread.length + 2) d .accept
    (BinarySpan.inward_run unread (StreamGuard.registers 0 base word (spare + 2) right) left) hw
  have hrestore : steps unmark ⟨.running unmark.start,
      BinarySpan.tape unread (StreamGuard.registers 0 base (word ++ [true, true]) spare right) left⟩ 1 =
      ⟨.halted .accept, StreamGuard.cursor (true :: unread) 0 base (word ++ [true, true]) spare left right⟩ := rfl
  obtain ⟨f, hf, hy⟩ := seq_bounded_runs work unmark _ _ _ e 1 .accept hx hrestore
  have hmark : steps mark ⟨.running mark.start, StreamGuard.cursor (true :: unread) 0 base word (spare + 2) left right⟩ 1 =
      ⟨.halted .accept, BinarySpan.tape unread (StreamGuard.registers 0 base word (spare + 2) right) left⟩ := rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs mark tail _ _ _ 1 f .accept hmark hy
  exact ⟨k, by simp only [runtime]; omega, hr⟩

def polynomial : Polynomial := [22, 4]

theorem runtime_le (remaining base written n : Nat) (h : remaining + base + written ≤ n) :
    runtime remaining base written ≤ polynomial.eval n := by
  have hp : polynomial.eval n = 4 * n + 22 := by simp [polynomial, Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  rw [runtime, hp]
  omega

end PNP.Intuitionistic.SATArithmetic.SystemFinish
