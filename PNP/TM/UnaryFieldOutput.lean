import PNP.TM.RemoteAdd
import PNP.TM.FramedSourceLoop

/-! Output navigation through a fixed number of unary fields. Depth controls
only the compiled navigation path; all field values remain on tape. -/
namespace PNP.TM.UnaryFieldOutput

open PNP.Strings Tape FramedOutput RemoteUnaryAppend PNP.Complexity

def data : List Nat → Nat → BitString → Nat → List Symbol → List Symbol
  | [], base, word, capacity, right => RemoteAdd.suffix base word capacity right
  | count :: fields, base, word, capacity, right =>
      List.replicate count .one ++ .mark :: data fields base word capacity right

def tape (fields : List Nat) (base : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  FramedSourceLoop.marked (data fields base word capacity right) left

def frame : List Nat → List Symbol → List Symbol
  | [], left => left
  | count :: fields, left => frame fields (innerFrame count left)

def size (states : Nat) : Nat → Nat
  | 0 => states
  | depth+1 => 2+(size states depth+2)

def through (M : TM n) : (depth : Nat) → TM (size n depth)
  | 0 => M
  | depth+1 => seq inward (seq (through M depth) outward)

theorem through_run (M : TM n) (fields : List Nat) (base : Nat) (word output : BitString)
    (capacity finalCapacity : Nat) (left right : List Symbol) (k : Nat)
    (h : steps M ⟨.running M.start, layout base word capacity (frame fields left) right⟩ k =
      ⟨.halted .accept, layout base output finalCapacity (frame fields left) right⟩) :
    ∃ j, j ≤ k+2*fields.sum+4*fields.length ∧
      steps (through M fields.length) ⟨.running (through M fields.length).start, tape fields base word capacity left right⟩ j =
        ⟨.halted .accept, tape fields base output finalCapacity left right⟩ := by
  induction fields generalizing left with
  | nil => exact ⟨k, by simp, h⟩
  | cons count fields ih =>
      obtain ⟨a, ha, ht⟩ := ih (innerFrame count left) h
      obtain ⟨b, hb, hu⟩ := seq_bounded_runs (through M fields.length) outward _ _ _ a (count+2) .accept ht
        (FramedSourceLoop.outward_run count (data fields base output finalCapacity right) left)
      obtain ⟨j, hj, hr⟩ := seq_bounded_runs inward (seq (through M fields.length) outward) _ _ _ (count+2) b .accept
        (FramedSourceLoop.inward_run count (data fields base word capacity right) left) hu
      exact ⟨j, by simp only [List.sum_cons, List.length_cons]; omega, hr⟩

def across (depth : Nat) (b : Bool) : TM (size 5 depth) := through (FramedOutput.bit b) depth

theorem across_run (fields : List Nat) (b : Bool) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2*fields.sum+4*fields.length+2*base+2*word.length+5 ∧
      steps (across fields.length b) ⟨.running (across fields.length b).start, tape fields base word (spare+1) left right⟩ k =
        ⟨.halted .accept, tape fields base (word ++ [b]) spare left right⟩ := by
  obtain ⟨k, hk, ht⟩ := through_run (FramedOutput.bit b) fields base word (word ++ [b]) (spare+1) spare left right
    (2*base+2*word.length+5) (bit_run b base word spare (frame fields left) right)
  exact ⟨k, by omega, ht⟩

def repeatBits (depth : Nat) (b : Bool) : TM (size 5 depth+5) := FramedFor.controller (across depth b)
def repeatRuntime (fields : List Nat) (count base written : Nat) : Nat :=
  count*(2*fields.sum+4*fields.length+2*base+2*written+4*count+9)+2

theorem repeat_run (fields : List Nat) (b : Bool) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ repeatRuntime fields count base word.length ∧
      steps (repeatBits fields.length b) ⟨.running (repeatBits fields.length b).start,
        tape (count :: fields) base word (count+spare) left right⟩ k =
        ⟨.halted .accept, tape fields base (word ++ List.replicate count b) spare (innerFrame count left) right⟩ := by
  let suffix := fun i => data fields base (word ++ List.replicate i b) (count-i+spare) right
  let bound := 2*fields.sum+4*fields.length+2*base+2*(word.length+count)+5
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run (across fields.length b) suffix count bound left (by
    intro i hi leftFrame
    obtain ⟨j, hj, hr⟩ := across_run fields b base (word ++ List.replicate i b) (count-(i+1)+spare) leftFrame right
    refine ⟨j, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate] at hj
      dsimp [bound]
      omega
    · have hc : count-(i+1)+spare+1 = count-i+spare := by omega
      simpa only [suffix, tape, hc, List.replicate_succ', List.append_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : bound+2*count+4 = 2*fields.sum+4*fields.length+2*base+2*word.length+4*count+9 := by dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [suffix, tape, data, FramedSourceLoop.inputTape, FramedSourceLoop.marked,
      List.replicate_zero, List.append_nil, Nat.sub_zero, Nat.sub_self, Nat.zero_add] using ht

theorem data_blank_tail (fields : List Nat) (base : Nat) (word : BitString) (capacity : Nat) :
    data fields base word capacity [] = data fields base word 0 [] ++ List.replicate capacity .blank := by
  induction fields with
  | nil => simp [data, RemoteAdd.suffix, List.append_assoc]
  | cons count fields ih => simp only [data, ih, List.cons_append, List.append_assoc]

theorem tape_blank_tail (fields : List Nat) (base : Nat) (word : BitString) (capacity : Nat) (left : List Symbol) :
    TapeEquiv (tape fields base word capacity left []) (tape fields base word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  change ListEquiv (data fields base word capacity []) (data fields base word 0 [])
  rw [data_blank_tail]
  exact trailing_blanks_equiv (data fields base word 0 []) capacity

theorem through_fields_run (M : TM n) (outerFields fields : List Nat) (base : Nat) (word output : BitString)
    (capacity finalCapacity : Nat) (left right : List Symbol) (k : Nat)
    (h : steps M ⟨.running M.start, tape fields base word capacity (frame outerFields left) right⟩ k =
      ⟨.halted .accept, tape fields base output finalCapacity (frame outerFields left) right⟩) :
    ∃ j, j ≤ k+2*outerFields.sum+4*outerFields.length ∧
      steps (through M outerFields.length) ⟨.running (through M outerFields.length).start,
        tape (outerFields ++ fields) base word capacity left right⟩ j =
        ⟨.halted .accept, tape (outerFields ++ fields) base output finalCapacity left right⟩ := by
  induction outerFields generalizing left with
  | nil => exact ⟨k, by simp, h⟩
  | cons count outerFields ih =>
      obtain ⟨a, ha, ht⟩ := ih (innerFrame count left) h
      obtain ⟨b, hb, hu⟩ := seq_bounded_runs (through M outerFields.length) outward _ _ _ a (count+2) .accept ht
        (FramedSourceLoop.outward_run count (data (outerFields ++ fields) base output finalCapacity right) left)
      obtain ⟨j, hj, hr⟩ := seq_bounded_runs inward (seq (through M outerFields.length) outward) _ _ _ (count+2) b .accept
        (FramedSourceLoop.inward_run count (data (outerFields ++ fields) base word capacity right) left) hu
      exact ⟨j, by simp only [List.sum_cons, List.length_cons]; omega, hr⟩

theorem through_transform_run (M : TM n) (outerFields before after : List Nat) (base finalBase : Nat)
    (word output : BitString) (capacity finalCapacity : Nat) (left right : List Symbol) (k : Nat)
    (h : steps M ⟨.running M.start, tape before base word capacity (frame outerFields left) right⟩ k =
      ⟨.halted .accept, tape after finalBase output finalCapacity (frame outerFields left) right⟩) :
    ∃ j, j ≤ k+2*outerFields.sum+4*outerFields.length ∧
      steps (through M outerFields.length) ⟨.running (through M outerFields.length).start,
        tape (outerFields ++ before) base word capacity left right⟩ j =
        ⟨.halted .accept, tape (outerFields ++ after) finalBase output finalCapacity left right⟩ := by
  induction outerFields generalizing left with
  | nil => exact ⟨k, by simp, h⟩
  | cons count outerFields ih =>
      obtain ⟨a, ha, ht⟩ := ih (innerFrame count left) h
      obtain ⟨b, hb, hu⟩ := seq_bounded_runs (through M outerFields.length) outward _ _ _ a (count+2) .accept ht
        (FramedSourceLoop.outward_run count (data (outerFields ++ after) finalBase output finalCapacity right) left)
      obtain ⟨j, hj, hr⟩ := seq_bounded_runs inward (seq (through M outerFields.length) outward) _ _ _ (count+2) b .accept
        (FramedSourceLoop.inward_run count (data (outerFields ++ before) base word capacity right) left) hu
      exact ⟨j, by simp only [List.sum_cons, List.length_cons]; omega, hr⟩

end PNP.TM.UnaryFieldOutput
