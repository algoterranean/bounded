import PNP.TM.FramedOutput

/-!
# Decrement a unary index while retaining its framed binary output

The eleven-state machine moves the right register mark left one cell, then
shifts each output bit into a temporary hole. The vacated cell joins the
trailing blank capacity. Both exterior frames and the left anchor stay fixed.
A zero index is left unchanged and accepted. One terminating blank suffices.
-/

namespace PNP.TM.FramedDecrement

open PNP.Strings SegmentScan FramedOutput

def carryState (b : Bool) : Fin 11 := if b then 6 else 5

def machine : TM 11 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 3, .mark, .right⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 3, .mark => ⟨.running 4, .blank, .right⟩
    | 4, .zero => ⟨.running 5, .blank, .left⟩
    | 4, .one => ⟨.running 6, .blank, .left⟩
    | 4, .blank => ⟨.running 8, .blank, .left⟩
    | 5, .blank => ⟨.running 7, .zero, .right⟩
    | 6, .blank => ⟨.running 7, .one, .right⟩
    | 7, .blank => ⟨.running 4, .blank, .right⟩
    | 8, .blank => ⟨.running 9, .blank, .left⟩
    | 9, .zero | 9, .one => ⟨.running 9, s, .left⟩
    | 9, .mark => ⟨.running 10, .mark, .left⟩
    | 10, .one => ⟨.running 10, .one, .left⟩
    | 10, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

/-- The head is on the next source bit, one cell right of the moving hole. -/
def shiftTape (written rest : BitString) (left right : List Symbol) : Tape :=
  fromRight (.blank :: ((written.map bitToSymbol).reverse ++ left))
    (rest.map bitToSymbol ++ .blank :: right)

theorem shift_bit (written rest : BitString) (b : Bool) (left right : List Symbol) :
    steps machine ⟨.running 4, shiftTape written (b :: rest) left right⟩ 3 =
      ⟨.running 4, shiftTape (written ++ [b]) rest left right⟩ := by
  let back := (written.map bitToSymbol).reverse ++ left
  let tail := rest.map bitToSymbol ++ .blank :: right
  have hread := step_left machine 4 (bitToSymbol b) .blank (.running (carryState b)) (.blank :: back) tail
    (by cases b <;> rfl)
  have hwrite := step_right machine (carryState b) .blank (bitToSymbol b) (.running 7) back (.blank :: tail)
    (by cases b <;> rfl)
  have hnext := step_right machine 7 .blank .blank (.running 4) (bitToSymbol b :: back) tail rfl
  have ht := chain (chain (j := 1) hread (k := 1) hwrite) (k := 1) hnext
  simpa [shiftTape, back, tail, List.map_append, List.reverse_append, List.append_assoc] using ht

theorem shift_word (written rest : BitString) (left right : List Symbol) :
    steps machine ⟨.running 4, shiftTape written rest left right⟩ (3 * rest.length) =
      ⟨.running 4, shiftTape (written ++ rest) [] left right⟩ := by
  induction rest generalizing written with
  | nil => simp
  | cons b rest ih =>
      have ht := chain (shift_bit written rest b left right) (ih (written ++ [b]))
      simpa [List.append_assoc, Nat.mul_add, Nat.add_comm] using ht

theorem enter (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout (index + 1) word (spare + 1) leftFrame rightFrame⟩
      (index + 5) =
      ⟨.running 4, shiftTape [] word (.mark :: (List.replicate index .one ++ .mark :: leftFrame))
        (List.replicate spare .blank ++ rightFrame)⟩ := by
  let left := List.replicate index Symbol.one ++ .mark :: leftFrame
  let tail := word.map bitToSymbol ++ .blank :: (List.replicate spare Symbol.blank ++ rightFrame)
  have hstart := step_right machine 0 .mark .mark (.running 1) leftFrame
    (List.replicate (index + 1) .one ++ .mark :: tail) rfl
  have hscan := scan_right machine 1 id (List.replicate (index + 1) .one) (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hscan
  have hback := step_left machine 1 .mark .mark (.running 2) (List.replicate (index + 1) .one ++ .mark :: leftFrame) tail rfl
  have hmark := step_right machine 2 .one .mark (.running 3) left (.mark :: tail) rfl
  have herase := step_right machine 3 .mark .blank (.running 4) (.mark :: left) tail rfl
  have hfirst := chain (chain (chain (j := 1) hstart hscan) (k := 1) hback)
    (k := 1) (by simpa [left, List.replicate_succ, fromLeft, fromRight] using hmark)
  have ht := chain hfirst (k := 1) herase
  have htime : 1 + (index + 1) + 1 + 1 + 1 = index + 5 := by omega
  rw [htime] at ht
  simpa [layout, shiftTape, left, tail, List.replicate_succ, List.append_assoc] using ht

theorem finish (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine
      ⟨.running 4, shiftTape word [] (.mark :: (List.replicate index .one ++ .mark :: leftFrame))
        (List.replicate spare .blank ++ rightFrame)⟩ (word.length + index + 4) =
      ⟨.halted .accept, layout index word (spare + 2) leftFrame rightFrame⟩ := by
  let left := List.replicate index Symbol.one ++ .mark :: leftFrame
  let tail := List.replicate spare Symbol.blank ++ rightFrame
  have hstop := step_left machine 4 .blank .blank (.running 8)
    (.blank :: ((word.map bitToSymbol).reverse ++ .mark :: left)) tail rfl
  have hhole := step_left machine 8 .blank .blank (.running 9)
    ((word.map bitToSymbol).reverse ++ .mark :: left) (.blank :: tail) rfl
  have hword := scan_bits_left machine 9 word (.mark :: left) (.blank :: .blank :: tail)
    (by intro b; cases b <;> rfl)
  have hmark := step_fromLeft machine 9 .mark .mark (.running 10) left
    (word.map bitToSymbol ++ .blank :: .blank :: tail) rfl
  have hindex := scan_left machine 10 id (List.replicate index .one) (.mark :: leftFrame)
    (.mark :: (word.map bitToSymbol ++ .blank :: .blank :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hindex
  have hhalt : steps machine ⟨.running 10, fromLeft (.mark :: leftFrame)
      (List.replicate index .one ++ .mark :: (word.map bitToSymbol ++ .blank :: .blank :: tail))⟩ 1 =
      ⟨.halted .accept, layout index word (spare + 2) leftFrame rightFrame⟩ := by
    simp [steps, step, machine, layout, fromLeft, fromRight, Tape.read, Tape.write,
      applyMove, tail, List.replicate_succ, List.append_assoc]
  have ht := chain (chain (chain (chain (chain (j := 1) hstop (k := 1) hhole) hword)
    (k := 1) hmark) hindex) hhalt
  have htime : 1 + 1 + word.length + 1 + index + 1 = word.length + index + 4 := by omega
  rw [htime] at ht
  exact ht

theorem run_succ (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout (index + 1) word (spare + 1) leftFrame rightFrame⟩
      (2 * index + 4 * word.length + 9) =
      ⟨.halted .accept, layout index word (spare + 2) leftFrame rightFrame⟩ := by
  have hshift := shift_word [] word (.mark :: (List.replicate index .one ++ .mark :: leftFrame))
    (List.replicate spare .blank ++ rightFrame)
  simp only [List.nil_append] at hshift
  have ht := chain (chain (enter index word spare leftFrame rightFrame) hshift)
    (finish index word spare leftFrame rightFrame)
  have htime : index + 5 + 3 * word.length + (word.length + index + 4) =
      2 * index + 4 * word.length + 9 := by omega
  rwa [htime] at ht

theorem run_zero (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout 0 word spare leftFrame rightFrame⟩ 3 =
      ⟨.halted .accept, layout 0 word spare leftFrame rightFrame⟩ := rfl

end PNP.TM.FramedDecrement
