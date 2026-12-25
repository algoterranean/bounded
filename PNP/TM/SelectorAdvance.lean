import PNP.TM.RemoteLoad
import PNP.TM.FramedSeed

/-!
# Advance the outer selector and clear the inner literal register

The thirty-two-state machine resets the inner register, promotes its left
mark to one (the adjacent right mark becomes the selector's new right mark),
then seeds a fresh zero register. No shifter for an arbitrary marked suffix
is assumed. Output and both exterior frames are preserved exactly.
-/

namespace PNP.TM.SelectorAdvance

open PNP.Strings SegmentScan FramedOutput PNP.Complexity

def promote : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.running 2, .one, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem promote_run (selector : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps promote ⟨.running promote.start, FramedFor.inputTape selector 0 word capacity left right⟩
      (2 * selector + 3) = ⟨.halted .accept, layout (selector + 1) word capacity left right⟩ := by
  let rest := .mark :: (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ right)
  have hs := step_right promote 0 .mark .mark (.running 1) left (List.replicate selector .one ++ .mark :: rest) rfl
  have hw := scan_right promote 1 id (List.replicate selector .one) (.mark :: left) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have ht := step_left promote 1 .mark .one (.running 2) (List.replicate selector .one ++ .mark :: left) rest rfl
  have hb := scan_left promote 2 id (List.replicate selector .one) (.mark :: left) (.one :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hb
  have hh : steps promote ⟨.running 2, fromLeft (.mark :: left) (List.replicate selector .one ++ .one :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight left (.mark :: (List.replicate selector .one ++ .one :: rest))⟩ := rfl
  have hr := chain (chain (chain (chain (j := 1) hs hw) (k := 1) ht) hb) hh
  have he : 1 + selector + 1 + selector + 1 = 2 * selector + 3 := by omega
  rw [he] at hr
  simpa [FramedFor.inputTape, layout, rest, List.replicate_succ', List.append_assoc] using hr

def tail : TM 14 := seq promote FramedSeed.machine
def machine : TM 32 := seq RemoteLoad.innerReset tail

def runtime (selector old written : Nat) : Nat := FramedReset.runtime old written + 6 * selector + 2 * written + 17

theorem run (selector old : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime selector old word.length ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape selector old word (spare + 2) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape (selector + 1) 0 word (spare + old + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := RemoteLoad.inner_reset selector old word (spare + 1) left right
  have hc : spare + 1 + old + 1 = spare + old + 2 := by omega
  rw [hc] at ht
  obtain ⟨b, hb, hu⟩ := FramedSeed.run (selector + 1) word (spare + old) left right
  obtain ⟨c, hd, hv⟩ := seq_bounded_runs promote FramedSeed.machine _ _ _ (2 * selector + 3) b .accept
    (promote_run selector word (spare + old + 2) left right) hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs RemoteLoad.innerReset tail _ _ _ a c .accept ht hv
  exact ⟨k, by simp only [runtime]; omega, hr⟩

def polynomial : Polynomial := [20, 17, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 17 * n + 20 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (selector old written n : Nat) (h : selector + old + written ≤ n) :
    runtime selector old written ≤ polynomial.eval n := by
  have hr := FramedReset.runtime_le old written n (by omega)
  rw [FramedReset.polynomial_eval] at hr
  rw [runtime, polynomial_eval]
  omega

end PNP.TM.SelectorAdvance
