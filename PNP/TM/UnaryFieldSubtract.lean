import PNP.TM.UnaryFieldArithmetic
import PNP.TM.FramedDecrement

/-! Saturating subtraction from an innermost accumulator by a selected unary
source field. Every source register, the word and the exterior frames survive.
The freed accumulator cells become trailing blank capacity. -/
namespace PNP.TM.UnaryFieldSubtract

open PNP.Strings PNP.Complexity Tape FramedOutput RemoteUnaryAppend UnaryFieldOutput

def pred (depth : Nat) := through FramedDecrement.machine depth
def predRuntime (fields : List Nat) (index written : Nat) : Nat :=
  2*fields.sum+4*fields.length+2*index+4*written+9

theorem pred_run (fields : List Nat) (index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) :
    ∃ k, k ≤ predRuntime fields index word.length ∧
      steps (pred fields.length) ⟨.running (pred fields.length).start,tape fields index word (spare+1) left right⟩ k =
        ⟨.halted .accept,tape fields (index-1) word (spare+min index 1+1) left right⟩ := by
  have hs : ∃ k, k ≤ 2*index+4*word.length+9 ∧
      steps FramedDecrement.machine
        ⟨.running FramedDecrement.machine.start,layout index word (spare+1) (frame fields left) right⟩ k =
        ⟨.halted .accept,layout (index-1) word (spare+min index 1+1) (frame fields left) right⟩ := by
    cases index with
    | zero => exact ⟨3,by omega,by simpa using FramedDecrement.run_zero word (spare+1) (frame fields left) right⟩
    | succ index => exact ⟨2*index+4*word.length+9,by omega,by
        simpa only [Nat.add_sub_cancel,Nat.min_eq_right (by omega : 1 ≤ index+1),Nat.add_assoc] using
          FramedDecrement.run_succ index word spare (frame fields left) right⟩
  obtain ⟨a,ha,ht⟩ := hs
  obtain ⟨k,hk,hr⟩ := through_transform_run FramedDecrement.machine fields [] [] index (index-1) word word
    (spare+1) (spare+min index 1+1) left right a ht
  exact ⟨k,by simp only [predRuntime]; omega,by simpa only [List.append_nil] using hr⟩

def loop (depth : Nat) : TM (size 11 depth+5) := FramedFor.controller (pred depth)
def returning (depth : Nat) : TM ((size 11 depth+5)+2) := seq (loop depth) outward
def machine (before after : Nat) : TM (size ((size 11 after+5)+2) before) := through (returning after) before

def loopRuntime (fields : List Nat) (count index written : Nat) : Nat :=
  count*(2*fields.sum+4*fields.length+2*index+2*count+4*written+13)+2

theorem loop_run (fields : List Nat) (count index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) :
    ∃ k, k ≤ loopRuntime fields count index word.length ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,tape (count :: fields) index word (spare+1) left right⟩ k =
        ⟨.halted .accept,tape fields (index-count) word (spare+min index count+1) (innerFrame count left) right⟩ := by
  let suffix := fun i => data fields (index-i) word (spare+min index i+1) right
  let bound := 2*fields.sum+4*fields.length+2*index+4*word.length+9
  obtain ⟨k,hk,ht⟩ := FramedSourceLoop.run (pred fields.length) suffix count bound left (by
    intro i hi leftFrame
    obtain ⟨j,hj,hr⟩ := pred_run fields (index-i) word (spare+min index i) leftFrame right
    have he : index-i-1 = index-(i+1) := by omega
    have hc : spare+min index i+min (index-i) 1+1 = spare+min index (i+1)+1 := by omega
    refine ⟨j,by dsimp [bound,predRuntime] at *; omega,?_⟩
    simpa only [suffix,tape,he,hc] using hr)
  refine ⟨k,?_,?_⟩
  · have he : bound+2*count+4 = 2*fields.sum+4*fields.length+2*index+2*count+4*word.length+13 := by dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [suffix,tape,data,FramedSourceLoop.inputTape,FramedSourceLoop.marked,
      Nat.sub_zero,Nat.min_zero,Nat.add_zero] using ht

def runtime (before after : List Nat) (count index written : Nat) : Nat :=
  loopRuntime after count index written+count+2+2*before.sum+4*before.length

theorem run (before after : List Nat) (count index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) :
    ∃ k, k ≤ runtime before after count index word.length ∧
      steps (machine before.length after.length)
        ⟨.running (machine before.length after.length).start,tape (before ++ count :: after) index word (spare+1) left right⟩ k =
        ⟨.halted .accept,tape (before ++ count :: after) (index-count) word (spare+min index count+1) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := loop_run after count index word spare (frame before left) right
  obtain ⟨b,hb,hu⟩ := seq_bounded_runs (loop after.length) outward _ _ _ a (count+2) .accept ht
    (FramedSourceLoop.outward_run count (data after (index-count) word (spare+min index count+1) right) (frame before left))
  obtain ⟨k,hk,hr⟩ := through_transform_run (returning after.length) before (count :: after) (count :: after)
    index (index-count) word word (spare+1) (spare+min index count+1) left right b hu
  exact ⟨k,by simp only [runtime]; omega,hr⟩

def polynomial : Polynomial := [4,17,4]

theorem runtime_le (before after : List Nat) (count index written limit : Nat)
    (h : before.sum+before.length+count+after.sum+after.length+index+written ≤ limit) :
    runtime before after count index written ≤ polynomial.eval limit := by
  have hp := Nat.mul_le_mul (show count ≤ limit by omega)
    (show 2*after.sum+4*after.length+2*index+2*count+4*written+13 ≤ 4*limit+13 by omega)
  have he : limit*(4*limit+13) = 4*limit*limit+13*limit := by simp [Nat.mul_add,Nat.mul_comm]
  rw [he] at hp
  have hn : polynomial.eval limit = 4*limit*limit+17*limit+4 := by
    simp [polynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
  rw [runtime,loopRuntime,hn]
  omega

def access (n : Nat) (source : Fin n) := machine source.val (n-(source.val+1))
def accessRuntime (fields : List Nat) (source index written : Nat) : Nat :=
  runtime (fields.take source) (fields.drop (source+1)) (UnaryFieldArithmetic.lookup fields source) index written

theorem access_run (fields : List Nat) (source : Fin n) (index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) (hlen : fields.length = n) :
    ∃ k, k ≤ accessRuntime fields source.val index word.length ∧
      steps (access n source) ⟨.running (access n source).start,tape fields index word (spare+1) left right⟩ k =
        ⟨.halted .accept,tape fields (index-UnaryFieldArithmetic.lookup fields source.val) word
          (spare+min index (UnaryFieldArithmetic.lookup fields source.val)+1) left right⟩ := by
  have hi : source.val < fields.length := by omega
  have hs := UnaryFieldArithmetic.split_lookup fields source.val hi
  have hb : (fields.take source.val).length = source.val := List.length_take_of_le (by omega)
  have ha : (fields.drop (source.val+1)).length = n-(source.val+1) := by simp only [List.length_drop,hlen]
  have go (before after : List Nat) (b a : Nat) (hb : before.length = b) (ha : after.length = a) :
      ∃ k, k ≤ runtime before after (UnaryFieldArithmetic.lookup fields source.val) index word.length ∧
        steps (machine b a) ⟨.running (machine b a).start,
          tape (before ++ UnaryFieldArithmetic.lookup fields source.val :: after) index word (spare+1) left right⟩ k =
          ⟨.halted .accept,tape (before ++ UnaryFieldArithmetic.lookup fields source.val :: after)
            (index-UnaryFieldArithmetic.lookup fields source.val) word
            (spare+min index (UnaryFieldArithmetic.lookup fields source.val)+1) left right⟩ := by
    subst b a
    exact run before after (UnaryFieldArithmetic.lookup fields source.val) index word spare left right
  simpa only [hs] using go (fields.take source.val) (fields.drop (source.val+1)) source.val (n-(source.val+1)) hb ha

theorem accessRuntime_le (fields : List Nat) (source index written limit : Nat)
    (hi : source < fields.length) (h : fields.sum+fields.length+index+written ≤ limit) :
    accessRuntime fields source index written ≤ polynomial.eval limit := by
  have hs := UnaryFieldArithmetic.split_lookup fields source hi
  have hn : (fields.take source).sum+(fields.take source).length+UnaryFieldArithmetic.lookup fields source+
      (fields.drop (source+1)).sum+(fields.drop (source+1)).length+index+written ≤ limit := by
    have hsum := congrArg List.sum hs
    have hlen := congrArg List.length hs
    simp only [List.sum_append_nat,List.sum_cons,List.length_append,List.length_cons] at hsum hlen
    omega
  exact runtime_le _ _ _ _ _ _ hn

theorem access_blank_tail (fields : List Nat) (source : Fin n) (index : Nat) (word : BitString)
    (left : List Symbol) (hlen : fields.length = n) :
    ∃ k, k ≤ accessRuntime fields source.val index word.length ∧ ∃ actual,
      steps (access n source) ⟨.running (access n source).start,tape fields index word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape fields (index-UnaryFieldArithmetic.lookup fields source.val) word 0 left []) := by
  obtain ⟨k,hk,ht⟩ := access_run fields source index word 0 left [] hlen
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (access n source) (tape_blank_tail fields index word 1 left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

end PNP.TM.UnaryFieldSubtract
