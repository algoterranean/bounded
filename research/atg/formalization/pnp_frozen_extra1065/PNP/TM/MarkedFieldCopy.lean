import PNP.TM.MarkedFieldOutput
import PNP.TM.FramedSeed

/-! Copy a unary source across arbitrary marked fields into the innermost unary
accumulator. The source controller, scanners, incrementer and register insertion
are concrete Turing machines. Only field positions are compiled constants. -/

namespace PNP.TM.MarkedFieldCopy

open PNP.Strings PNP.Complexity FramedOutput RemoteUnaryAppend
open MarkedFieldOutput FixedFrameScan

def body (depth : Nat) := through FramedIncrement.machine depth

theorem body_run (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k ≤ 2 * volume fields + 4 * fields.length + 2 * index + 2 * word.length + 9 ∧
      steps (body fields.length) ⟨.running (body fields.length).start,
        tape fields (RemoteAdd.suffix index word (spare+2) right) left⟩ k =
        ⟨.halted .accept, tape fields (RemoteAdd.suffix (index+1) word (spare+1) right) left⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedIncrement.run index word spare (frame fields left) right
  obtain ⟨k, hk, hr⟩ := through_run FramedIncrement.machine fields _ _ left a hc ht
  exact ⟨k, by omega, hr⟩

def loop (depth : Nat) := FramedFor.controller (body depth)
def returning (depth : Nat) := seq (loop depth) outward
def machine (before after : Nat) := through (returning after) before

def loopRuntime (fields : List (List Symbol)) (count index written : Nat) : Nat :=
  count * (2 * volume fields + 4 * fields.length + 2 * index + 4 * count + 2 * written + 13) + 2

theorem loop_run (fields : List (List Symbol)) (count index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k ≤ loopRuntime fields count index word.length ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,
        tape (List.replicate count .one :: fields) (RemoteAdd.suffix index word (count+spare+1) right) left⟩ k =
        ⟨.halted .accept, tape fields (RemoteAdd.suffix (index+count) word (spare+1) right) (innerFrame count left)⟩ := by
  let suffix := fun i => data fields (RemoteAdd.suffix (index+i) word (count-i+spare+1) right)
  let bound := 2 * volume fields + 4 * fields.length + 2 * (index+count) + 2 * word.length + 9
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run (body fields.length) suffix count bound left (by
    intro i hi leftFrame
    obtain ⟨j, hj, hr⟩ := body_run fields (index+i) word (count-(i+1)+spare) leftFrame right hc
    have hcap : count-(i+1)+spare+2 = count-i+spare+1 := by omega
    refine ⟨j, by dsimp [bound]; omega, ?_⟩
    simpa only [suffix, tape, hcap, Nat.add_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : bound + 2 * count + 4 =
        2 * volume fields + 4 * fields.length + 2 * index + 4 * count + 2 * word.length + 13 := by
      dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [suffix, tape, data, FramedSourceLoop.inputTape, FramedSourceLoop.marked,
      Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self] using ht

def runtime (before after : List (List Symbol)) (count index written : Nat) : Nat :=
  loopRuntime after count index written + count + 2 + 2 * volume before + 4 * before.length

theorem run (before after : List (List Symbol)) (count index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hb : Clean before) (ha : Clean after) :
    ∃ k, k ≤ runtime before after count index word.length ∧
      steps (machine before.length after.length) ⟨.running (machine before.length after.length).start,
        tape (before ++ List.replicate count .one :: after)
          (RemoteAdd.suffix index word (count+spare+1) right) left⟩ k =
        ⟨.halted .accept, tape (before ++ List.replicate count .one :: after)
          (RemoteAdd.suffix (index+count) word (spare+1) right) left⟩ := by
  obtain ⟨a, ha', ht⟩ := loop_run after count index word spare (frame before left) right ha
  obtain ⟨b, hb', hu⟩ := seq_bounded_runs (loop after.length) outward _ _ _ a (count+2) .accept ht
    (FramedSourceLoop.outward_run count (data after (RemoteAdd.suffix (index+count) word (spare+1) right))
      (frame before left))
  obtain ⟨k, hk, hr⟩ := through_run (returning after.length) before _ _ left b hb hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [tape, data_append] using hr

def polynomial : Polynomial := [4,17,4]

theorem runtime_le (before after : List (List Symbol)) (count index written n : Nat)
    (h : volume before + before.length + count + volume after + after.length + index + written ≤ n) :
    runtime before after count index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * volume after + 4 * after.length + 2 * index + 4 * count + 2 * written + 13 ≤ 4*n+13 by omega)
  have he : n*(4*n+13) = 4*n*n+13*n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  have hn : polynomial.eval n = 4*n*n+17*n+4 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [runtime, loopRuntime, hn]
  omega

def save (depth : Nat) := through FramedSeed.machine depth
def saveRuntime (fields : List (List Symbol)) (index written : Nat) : Nat :=
  2 * volume fields + 4 * fields.length + 2 * index + 2 * written + 8

theorem save_run (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k ≤ saveRuntime fields index word.length ∧
      steps (save fields.length) ⟨.running (save fields.length).start,
        tape fields (RemoteAdd.suffix index word (spare+2) right) left⟩ k =
        ⟨.halted .accept, tape (fields ++ [List.replicate index .one])
          (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedSeed.run index word spare (frame fields left) right
  obtain ⟨k, hk, hr⟩ := through_run FramedSeed.machine fields _ _ left a hc ht
  refine ⟨k, by simp only [saveRuntime]; omega, ?_⟩
  simpa only [tape, data_append] using hr

def append (before after : Nat) := seq (machine before after) (save (before+1+after))
def appendRuntime (before after : List (List Symbol)) (count written : Nat) : Nat :=
  runtime before after count 0 written +
    saveRuntime (before ++ List.replicate count .one :: after) count written

theorem append_run (before after : List (List Symbol)) (count : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hb : Clean before) (ha : Clean after) :
    ∃ k, k ≤ appendRuntime before after count word.length ∧
      steps (append before.length after.length) ⟨.running (append before.length after.length).start,
        tape (before ++ List.replicate count .one :: after)
          (RemoteAdd.suffix 0 word (count+spare+2) right) left⟩ k =
        ⟨.halted .accept, tape ((before ++ List.replicate count .one :: after) ++ [List.replicate count .one])
          (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  have hclean : Clean (before ++ List.replicate count .one :: after) := by
    intro f hf s hs
    rcases List.mem_append.mp hf with hf | hf
    · exact hb f hf s hs
    · rcases List.mem_cons.mp hf with hf | hf
      · subst f; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; decide
      · exact ha f hf s hs
  obtain ⟨a, ha', ht⟩ := run before after count 0 word (spare+1) left right hb ha
  obtain ⟨b, hb', hu⟩ := save_run (before ++ List.replicate count .one :: after) count word spare left right hclean
  have hlen : (before ++ List.replicate count .one :: after).length = before.length+1+after.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [hlen] at hu
  simp only [Nat.zero_add, Nat.add_assoc] at ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (machine before.length after.length) (save (before.length+1+after.length))
    _ _ _ a b .accept ht hu
  exact ⟨k, by simp only [appendRuntime]; omega, hr⟩

def appendPolynomial : Polynomial := [16,21,4]

theorem appendRuntime_le (before after : List (List Symbol)) (count written n : Nat)
    (h : volume before + before.length + count + volume after + after.length + written ≤ n) :
    appendRuntime before after count written ≤ appendPolynomial.eval n := by
  have ht := runtime_le before after count 0 written n (by omega)
  have hs : saveRuntime (before ++ List.replicate count .one :: after) count written ≤ 4*n+12 := by
    simp only [saveRuntime, volume_append, volume_cons, List.length_replicate, List.length_append, List.length_cons]
    omega
  simp only [appendRuntime, appendPolynomial, polynomial, Polynomial.eval, Nat.mul_zero,
    Nat.add_zero, Nat.mul_add] at *
  omega

end PNP.TM.MarkedFieldCopy
