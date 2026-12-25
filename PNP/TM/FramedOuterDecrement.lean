import PNP.TM.FramedDecrement
import PNP.TM.FieldHoleShift
import PNP.TM.RemoteUnaryAppend

/-! Decrement the outer of two unary registers while preserving the inner
register and binary output. A reflected field shifter moves the inner field
left; the existing bit shifter closes the remaining hole. -/

namespace PNP.TM.FramedOuterDecrement

open PNP.Strings SegmentScan FramedOutput RemoteUnaryAppend

def entry : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 3, .mark, .right⟩
    | 3, .mark => ⟨.halted .accept, .blank, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def close : TM 12 := TapeMirror.machine (FieldHoleShift.machine 1)
def seekBits : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .blank => ⟨.halted .accept, .blank, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def shift : TM 11 := { FramedDecrement.machine with start := 4 }
def finish : TM 13 := seq shift outward
def writeBits : TM 15 := seq seekBits finish
def closeField : TM 27 := seq close writeBits
def machine : TM 31 := seq entry closeField

def hole (count index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  fromRight (.mark :: innerFrame count left) (.blank :: (List.replicate index .one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity .blank ++ right)))

def closed (count index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  fromRight (innerFrame index (innerFrame count left)) (.mark :: .blank ::
    (word.map bitToSymbol ++ List.replicate capacity .blank ++ right))

theorem enter (count index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps entry ⟨.running entry.start, FramedFor.inputTape (count + 1) index word capacity left right⟩
      (count + 5) = ⟨.halted .accept, hole count index word capacity left right⟩ := by
  let tail := List.replicate index Symbol.one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity .blank ++ right)
  have h0 := step_right entry 0 .mark .mark (.running 1) left (List.replicate (count + 1) .one ++ .mark :: tail) rfl
  have h1 := scan_right entry 1 id (List.replicate (count + 1) .one) (.mark :: left) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_left entry 1 .mark .mark (.running 2) (List.replicate (count + 1) .one ++ .mark :: left) tail rfl
  have h3 : steps entry ⟨.running 2, fromLeft (List.replicate (count + 1) .one ++ .mark :: left) (.mark :: tail)⟩ 2 =
      ⟨.halted .accept, hole count index word capacity left right⟩ := by
    simp only [List.replicate_succ, List.cons_append]
    rfl
  have ht := chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3
  simpa [FramedFor.inputTape, tail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem close_run (count index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps close ⟨.running close.start, hole count index word capacity left right⟩ (3 * (index + 1) + 1) =
      ⟨.halted .accept, closed count index word capacity left right⟩ := by
  have hc : FixedFrameScan.Clean [List.replicate index Symbol.one] := by
    intro field hf s hs
    simp only [List.mem_singleton] at hf
    subst field
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    decide
  have ht := congrArg TapeMirror.config (FieldHoleShift.run [List.replicate index Symbol.one]
    (word.map bitToSymbol ++ List.replicate capacity .blank ++ right) (.mark :: innerFrame count left) rfl hc)
  rw [← TapeMirror.steps] at ht
  simpa [close, hole, closed, innerFrame, FieldHoleShift.word, TapeMirror.config, TapeMirror.tape,
    fromRight, List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_replicate] using ht

theorem seek_run (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps seekBits ⟨.running seekBits.start, closed count index word (spare + 1) left right⟩ 2 =
      ⟨.halted .accept, FramedDecrement.shiftTape [] word (.mark :: innerFrame index (innerFrame count left))
        (List.replicate spare .blank ++ right)⟩ := by
  simp only [closed, FramedDecrement.shiftTape, List.replicate_succ, List.cons_append, List.append_assoc]
  cases word <;> rfl

theorem shift_run (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps shift ⟨.running shift.start,
      FramedDecrement.shiftTape [] word (.mark :: innerFrame index (innerFrame count left))
        (List.replicate spare .blank ++ right)⟩ (4 * word.length + index + 4) =
      ⟨.halted .accept, layout index word (spare + 2) (innerFrame count left) right⟩ := by
  have heq (c : Config 11) (k : Nat) : steps shift c k = steps FramedDecrement.machine c k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [steps, ih]; rfl
  have ht := chain (FramedDecrement.shift_word [] word (.mark :: innerFrame index (innerFrame count left))
    (List.replicate spare Symbol.blank ++ right)) (FramedDecrement.finish index word spare (innerFrame count left) right)
  rw [heq]
  simpa only [List.nil_append, show 3 * word.length + (word.length + index + 4) = 4 * word.length + index + 4 by omega]
    using ht

theorem run_succ (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * count + 4 * index + 4 * word.length + 17 ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape (count + 1) index word (spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape count index word (spare + 2) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs shift outward _ _ _ (4 * word.length + index + 4) (count + 2) .accept
    (shift_run count index word spare left right) (outward_run count index word (spare + 2) left right)
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs seekBits finish _ _ _ 2 a .accept (seek_run count index word spare left right) ht
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs close writeBits _ _ _ (3 * (index + 1) + 1) b .accept
    (close_run count index word (spare + 1) left right) hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs entry closeField _ _ _ (count + 5) c .accept
    (enter count index word (spare + 1) left right) hv
  exact ⟨k, by omega, hr⟩

end PNP.TM.FramedOuterDecrement
