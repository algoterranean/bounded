import PNP.TM.TripleMark

/-! Install a temporary return address in three interior bound cells, visit a
remote delimiter, and restore the original bound. The caller may change the
workspace to the left of the remote delimiter between `visit` and `return`. -/

namespace PNP.TM.MarkedReturn

open SegmentScan TripleMark

/-- `middle` is in left-zipper order. Five bound ones supply a guard on each
side of the three cells used for the temporary return address. -/
def inputTape (middle outer tail : List Symbol) : Tape :=
  fromRight (middle ++ delimiter ++ outer) (.one :: .one :: .one :: .one :: .one :: tail)

def markedTape (middle outer tail : List Symbol) : Tape :=
  fromLeft ((.one :: middle) ++ delimiter ++ outer) (delimiter ++ .one :: tail)

/-- Head on the leftmost cell of the remote delimiter; arbitrary outer
workspace remains entirely to the left of the head. -/
def outerTape (middle outer tail : List Symbol) : Tape :=
  fromRight outer (delimiter ++ (.one :: middle).reverse ++ delimiter ++ .one :: tail)

def install : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .one, .right⟩
    | 1, .one => ⟨.running 2, .mark, .right⟩
    | 2, .one => ⟨.running 3, .mark, .right⟩
    | 3, .one => ⟨.running 4, .mark, .left⟩
    | 4, .mark => ⟨.running 5, .mark, .left⟩
    | 5, .mark => ⟨.running 6, .mark, .left⟩
    | 6, .one => ⟨.halted .accept, .one, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def skip : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .right⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def restore : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.running 3, .one, .left⟩
    | 3, .one => ⟨.halted .accept, .one, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem install_exact (middle outer tail : List Symbol) :
    steps install ⟨.running install.start, inputTape middle outer tail⟩ 7 =
      ⟨.halted .accept, markedTape middle outer tail⟩ := by rfl

theorem skip_exact (middle outer tail : List Symbol) :
    steps skip ⟨.running skip.start, outerTape middle outer tail⟩ 3 =
      ⟨.halted .accept, fromRight (delimiter ++ outer)
        ((.one :: middle).reverse ++ delimiter ++ .one :: tail)⟩ := by rfl

theorem restore_exact (middle outer tail : List Symbol) :
    steps restore ⟨.running restore.start,
      fromRight (.mark :: .mark :: ((.one :: middle) ++ delimiter ++ outer)) (.mark :: .one :: tail)⟩ 4 =
      ⟨.halted .accept, inputTape middle outer tail⟩ := by rfl

def visit : TM 10 := seq install (scanner .left)
def returnTail : TM 7 := seq (scanner .right) restore
def returnMachine : TM 10 := seq skip returnTail
def machine : TM 20 := seq visit returnMachine

theorem visit_run (middle outer tail : List Symbol)
    (h : Route 0 (.one :: middle) 0) :
    ∃ k, k ≤ middle.length + 11 ∧
      steps visit ⟨.running visit.start, inputTape middle outer tail⟩ k =
        ⟨.halted .accept, outerTape middle outer tail⟩ := by
  have hs := find_left h outer (delimiter ++ .one :: tail)
  have hs' : steps (scanner .left) ⟨.running 0, markedTape middle outer tail⟩
      (middle.length + 1 + 3) = ⟨.halted .accept, outerTape middle outer tail⟩ := by
    simpa [markedTape, outerTape, delimiter, fromLeft, fromRight, List.append_assoc] using hs
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs install (scanner .left) _ _ _ 7
    (middle.length + 1 + 3) .accept (install_exact middle outer tail) hs'
  exact ⟨k, by omega, ht⟩

/-- This theorem permits *any* outer workspace. In particular a counter
subroutine can update it before returning, without changing the return path. -/
theorem return_run (middle outer tail : List Symbol)
    (h : Route 0 (.one :: middle).reverse 0) :
    ∃ k, k ≤ middle.length + 11 ∧
      steps returnMachine ⟨.running returnMachine.start, outerTape middle outer tail⟩ k =
        ⟨.halted .accept, inputTape middle outer tail⟩ := by
  have hs := find_right h (delimiter ++ outer) (.one :: tail)
  simp only [List.reverse_reverse] at hs
  obtain ⟨j, hj, ht⟩ := seq_bounded_runs (scanner .right) restore _ _ _
    ((.one :: middle).reverse.length + 3) 4 .accept hs (by
      simpa only [List.append_assoc] using restore_exact middle outer tail)
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs skip returnTail _ _ _ 3 j .accept
    (skip_exact middle outer tail) ht
  simp only [List.length_reverse, List.length_cons] at hj
  exact ⟨k, by omega, hu⟩

theorem round_trip (middle outer tail : List Symbol)
    (outward : Route 0 (.one :: middle) 0)
    (inward : Route 0 (.one :: middle).reverse 0) :
    ∃ k, k ≤ 2 * middle.length + 22 ∧
      steps machine ⟨.running machine.start, inputTape middle outer tail⟩ k =
        ⟨.halted .accept, inputTape middle outer tail⟩ := by
  obtain ⟨i, hi, ht⟩ := visit_run middle outer tail outward
  obtain ⟨j, hj, hu⟩ := return_run middle outer tail inward
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs visit returnMachine _ _ _ i j .accept ht hu
  exact ⟨k, by omega, hv⟩

end PNP.TM.MarkedReturn
