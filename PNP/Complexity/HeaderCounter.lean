import PNP.Complexity.TransitionRowCounter
import PNP.TM.OuterCounterRestore

/-! Header cursor advancement and reusable counter restoration on the same
protected layout as the dynamic row validator. -/

namespace PNP.Complexity.HeaderCounter

open PNP.Strings PNP.TM
open TransitionRowCounter (layout remoteTape)

def advance : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .mark, .left⟩
    | 0, .one => ⟨.running 1, .mark, .left⟩
    | 1, .mark => ⟨.running 2, .blank, .right⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem advance_exact (bound gap used remaining : Nat) (bit : Bool) (suffix : BitString)
    (word older : List Symbol) :
    steps advance ⟨.running advance.start, layout bound gap used remaining (bit :: suffix) word older⟩ 3 =
      ⟨.halted .accept, layout bound (gap + 1) used remaining suffix word older⟩ := by
  cases bit <;> cases suffix <;>
    simp only [layout, GapValidatedList.resumeTape, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.replicate_succ] <;> rfl

def restoreTail : TM 16 := seq OuterCounterRestore.machine TransitionRowNavigation.returnMachine
def restore : TM 29 := seq TransitionRowNavigation.visit restoreTail

theorem remote_restore (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) :
    steps OuterCounterRestore.machine ⟨.running OuterCounterRestore.machine.start,
      remoteTape bound gap used remaining input word older⟩ (2 * used + 5) =
      ⟨.halted .accept, remoteTape bound gap 0 (used + remaining) input word older⟩ :=
  OuterCounterRestore.restore_exact used remaining older _

theorem restore_run (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * (bound + gap + word.length + used) + 35 ∧
      steps restore ⟨.running restore.start, layout bound gap used remaining input word older⟩ k =
        ⟨.halted .accept, layout bound gap 0 (used + remaining) input word older⟩ := by
  obtain ⟨i, hi, ht⟩ := TransitionRowNavigation.visit_run bound gap input word
    (OuterCounter.frame used remaining older) hb hw
  obtain ⟨j, hj, hu⟩ := TransitionRowNavigation.return_run bound gap input word
    (OuterCounter.frame 0 (used + remaining) older) hb hw
  obtain ⟨a, ha, hv⟩ := seq_bounded_runs OuterCounterRestore.machine TransitionRowNavigation.returnMachine
    _ _ _ (2 * used + 5) j .accept (remote_restore bound gap used remaining input word older) hu
  obtain ⟨k, hk, hz⟩ := seq_bounded_runs TransitionRowNavigation.visit restoreTail _ _ _ i a .accept ht hv
  exact ⟨k, by omega, hz⟩

end PNP.Complexity.HeaderCounter
