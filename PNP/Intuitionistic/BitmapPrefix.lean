import PNP.Intuitionistic.InitialCellBitmap

/-! Append raw bitmap bits across a fixed number of unary fields and a binary
input segment. Depth controls only a compile-time navigation path. The row
assembler instantiates depths 1, 2, 3 and 4; all numeric counts live on tape. -/
namespace PNP.Intuitionistic.SATArithmetic.BitmapPrefix

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity
open PNP.TM.RemoteUnaryAppend

def data : List Nat → BitString → Nat → BitString → Nat → List Symbol → List Symbol
  | [], input, base, word, capacity, right => InitialCellBitmap.rest input base word capacity right
  | count :: fields, input, base, word, capacity, right =>
      List.replicate count .one ++ .mark :: data fields input base word capacity right

def tape (fields : List Nat) (input : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  FramedSourceLoop.marked (data fields input base word capacity right) left

def size : Nat → Nat
  | 0 => 9
  | depth + 1 => 2 + (size depth + 2)

def across : (depth : Nat) → Bool → TM (size depth)
  | 0, b => seq BinarySpan.inward (seq (FramedOutput.bit b) BinarySpan.outward)
  | depth + 1, b => seq RemoteUnaryAppend.inward (seq (across depth b) RemoteUnaryAppend.outward)

theorem across_run (fields : List Nat) (b : Bool) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * fields.sum + 4 * fields.length + 2 * input.length + 2 * base + 2 * word.length + 9 ∧
      steps (across fields.length b) ⟨.running (across fields.length b).start, tape fields input base word (spare + 1) left right⟩ k =
        ⟨.halted .accept, tape fields input base (word ++ [b]) spare left right⟩ := by
  induction fields generalizing left with
  | nil =>
      obtain ⟨a, ha, ht⟩ := seq_bounded_runs (FramedOutput.bit b) BinarySpan.outward _ _ _
        (2 * base + 2 * word.length + 5) (input.length + 2) .accept
        (bit_run b base word spare (BinarySpan.frame input left) right)
        (BinarySpan.outward_run input (RemoteAdd.suffix base (word ++ [b]) spare right) left)
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward (seq (FramedOutput.bit b) BinarySpan.outward) _ _ _ (input.length + 2) a .accept
        (BinarySpan.inward_run input (RemoteAdd.suffix base word (spare + 1) right) left) ht
      exact ⟨k, by simp only [List.sum_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]; omega, hr⟩
  | cons count fields ih =>
      obtain ⟨a, ha, ht⟩ := ih (innerFrame count left)
      obtain ⟨j, hj, hu⟩ := seq_bounded_runs (across fields.length b) RemoteUnaryAppend.outward _ _ _ a (count + 2) .accept
        ht (FramedSourceLoop.outward_run count (data fields input base (word ++ [b]) spare right) left)
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs RemoteUnaryAppend.inward (seq (across fields.length b) RemoteUnaryAppend.outward)
        _ _ _ (count + 2) j .accept
        (FramedSourceLoop.inward_run count (data fields input base word (spare + 1) right) left) hu
      exact ⟨k, by simp only [List.sum_cons, List.length_cons]; omega, hr⟩

def repeatBits (depth : Nat) (b : Bool) : TM (size depth + 5) := FramedFor.controller (across depth b)
def repeatRuntime (fields : List Nat) (count inputLength base written : Nat) : Nat :=
  count * (2 * fields.sum + 4 * fields.length + 2 * inputLength + 2 * base + 2 * written + 4 * count + 13) + 2

theorem repeat_run (fields : List Nat) (b : Bool) (count : Nat) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ repeatRuntime fields count input.length base word.length ∧
      steps (repeatBits fields.length b) ⟨.running (repeatBits fields.length b).start,
        tape (count :: fields) input base word (count + spare) left right⟩ k =
        ⟨.halted .accept, tape fields input base (word ++ List.replicate count b) spare (innerFrame count left) right⟩ := by
  let suffix := fun i => data fields input base (word ++ List.replicate i b) (count - i + spare) right
  let bound := 2 * fields.sum + 4 * fields.length + 2 * input.length + 2 * base + 2 * (word.length + count) + 9
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run (across fields.length b) suffix count bound left (by
    intro i hi frame
    obtain ⟨j, hj, hr⟩ := across_run fields b input base (word ++ List.replicate i b) (count - (i + 1) + spare) frame right
    refine ⟨j, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate] at hj
      dsimp [bound]
      omega
    · have hcap : count - (i + 1) + spare + 1 = count - i + spare := by omega
      simpa only [suffix, tape, hcap, List.replicate_succ', List.append_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : bound + 2 * count + 4 = 2 * fields.sum + 4 * fields.length + 2 * input.length + 2 * base + 2 * word.length + 4 * count + 13 := by
      dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [suffix, tape, data, FramedSourceLoop.inputTape, FramedSourceLoop.marked,
      List.replicate_zero, List.append_nil, Nat.sub_zero, Nat.sub_self, Nat.zero_add] using ht

theorem data_blank_tail (fields : List Nat) (input : BitString) (base : Nat) (word : BitString) (capacity : Nat) :
    data fields input base word capacity [] = data fields input base word 0 [] ++ List.replicate capacity .blank := by
  induction fields with
  | nil => simp [data, InitialCellBitmap.rest, RemoteAdd.suffix, List.append_assoc]
  | cons count fields ih => simp only [data, ih, List.cons_append, List.append_assoc]

theorem tape_blank_tail (fields : List Nat) (input : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (tape fields input base word capacity left []) (tape fields input base word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  change ListEquiv (data fields input base word capacity []) (data fields input base word 0 [])
  rw [data_blank_tail]
  exact trailing_blanks_equiv (data fields input base word 0 []) capacity

end PNP.Intuitionistic.SATArithmetic.BitmapPrefix
