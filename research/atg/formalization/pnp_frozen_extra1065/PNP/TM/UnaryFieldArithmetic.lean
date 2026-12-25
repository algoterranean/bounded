import PNP.TM.UnaryFieldOutput
import PNP.TM.FramedAffine
import PNP.TM.FramedSeed

/-! Arithmetic for a fixed bank of unary source fields and an innermost
accumulator. Source positions and offsets are compiled constants; source
values, accumulator, output and both exterior frames remain tape data. -/
namespace PNP.TM.UnaryFieldArithmetic

open PNP.Strings FramedOutput RemoteUnaryAppend Tape PNP.Complexity UnaryFieldOutput

def addBody (depth : Nat) : TM (size 10 depth) := through FramedIncrement.machine depth

theorem addBody_run (fields : List Nat) (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2*fields.sum+4*fields.length+2*index+2*word.length+9 ∧
      steps (addBody fields.length) ⟨.running (addBody fields.length).start, tape fields index word (spare+2) left right⟩ k =
        ⟨.halted .accept,tape fields (index+1) word (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedIncrement.run index word spare (frame fields left) right
  obtain ⟨k, hk, hr⟩ := through_transform_run FramedIncrement.machine fields [] [] index (index+1) word word
    (spare+2) (spare+1) left right a ht
  exact ⟨k, by omega, by simpa only [List.append_nil] using hr⟩

def addLoop (depth : Nat) : TM (size 10 depth+5) := FramedFor.controller (addBody depth)
def addReturn (depth : Nat) : TM ((size 10 depth+5)+2) := seq (addLoop depth) outward
def add (before after : Nat) : TM (size ((size 10 after+5)+2) before) := through (addReturn after) before

def loopRuntime (fields : List Nat) (count index written : Nat) : Nat :=
  count*(2*fields.sum+4*fields.length+2*index+4*count+2*written+13)+2

theorem loop_run (fields : List Nat) (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ loopRuntime fields count index word.length ∧
      steps (addLoop fields.length) ⟨.running (addLoop fields.length).start,
        tape (count :: fields) index word (count+spare+1) left right⟩ k =
        ⟨.halted .accept,tape fields (index+count) word (spare+1) (innerFrame count left) right⟩ := by
  let suffix := fun i => data fields (index+i) word (count-i+spare+1) right
  let bound := 2*fields.sum+4*fields.length+2*(index+count)+2*word.length+9
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run (addBody fields.length) suffix count bound left (by
    intro i hi leftFrame
    obtain ⟨j, hj, hr⟩ := addBody_run fields (index+i) word (count-(i+1)+spare) leftFrame right
    have hc : count-(i+1)+spare+2 = count-i+spare+1 := by omega
    refine ⟨j, by dsimp [bound]; omega, ?_⟩
    simpa only [suffix, tape, hc, Nat.add_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : bound+2*count+4 = 2*fields.sum+4*fields.length+2*index+4*count+2*word.length+13 := by dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [suffix, tape, data, FramedSourceLoop.inputTape, FramedSourceLoop.marked,
      Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self] using ht

def runtime (before after : List Nat) (count index written : Nat) : Nat :=
  loopRuntime after count index written+count+2+2*before.sum+4*before.length

theorem add_run (before after : List Nat) (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime before after count index word.length ∧
      steps (add before.length after.length) ⟨.running (add before.length after.length).start,
        tape (before ++ count :: after) index word (count+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (before ++ count :: after) (index+count) word (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := loop_run after count index word spare (frame before left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs (addLoop after.length) outward _ _ _ a (count+2) .accept ht
    (FramedSourceLoop.outward_run count (data after (index+count) word (spare+1) right) (frame before left))
  obtain ⟨k, hk, hr⟩ := through_transform_run (addReturn after.length) before (count :: after) (count :: after)
    index (index+count) word word (count+spare+1) (spare+1) left right b hu
  exact ⟨k, by simp only [runtime]; omega, hr⟩

def polynomial : Polynomial := [4,17,4]

theorem runtime_le (before after : List Nat) (count index written n : Nat)
    (h : before.sum+before.length+count+after.sum+after.length+index+written ≤ n) :
    runtime before after count index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2*after.sum+4*after.length+2*index+4*count+2*written+13 ≤ 4*n+13 by omega)
  have he : n*(4*n+13) = 4*n*n+13*n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  have hn : polynomial.eval n = 4*n*n+17*n+4 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [runtime, loopRuntime, hn]
  omega

def offset (depth value : Nat) := through (FramedAffine.offsetMachine value) depth
def offsetRuntime (fields : List Nat) (value index written : Nat) : Nat :=
  FramedAffine.offsetRuntime value index written+2*fields.sum+4*fields.length

theorem offset_run (fields : List Nat) (value index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ offsetRuntime fields value index word.length ∧
      steps (offset fields.length value) ⟨.running (offset fields.length value).start,
        tape fields index word (value+spare+1) left right⟩ k =
        ⟨.halted .accept,tape fields (index+value) word (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedAffine.offset_run value index word spare (frame fields left) right
  obtain ⟨k, hk, hr⟩ := through_transform_run (FramedAffine.offsetMachine value) fields [] [] index (index+value)
    word word (value+spare+1) (spare+1) left right a ht
  exact ⟨k, by simp only [offsetRuntime]; omega, by simpa only [List.append_nil] using hr⟩

def offsetPolynomial (value : Nat) : Polynomial := Polynomial.add (FramedAffine.offsetPolynomial value) [0,4]

theorem offsetRuntime_le (fields : List Nat) (value index written n : Nat) (h : fields.sum+fields.length+index+written ≤ n) :
    offsetRuntime fields value index written ≤ (offsetPolynomial value).eval n := by
  have ht := FramedAffine.offsetRuntime_le value index written n (by omega)
  simp only [offsetRuntime, offsetPolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

def save (depth : Nat) : TM (size 11 depth) := through FramedSeed.machine depth
def saveRuntime (fields : List Nat) (index written : Nat) : Nat := 2*fields.sum+4*fields.length+2*index+2*written+8

theorem save_run (fields : List Nat) (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ saveRuntime fields index word.length ∧
      steps (save fields.length) ⟨.running (save fields.length).start,tape fields index word (spare+2) left right⟩ k =
        ⟨.halted .accept,tape (fields ++ [index]) 0 word (spare+1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedSeed.run index word spare (frame fields left) right
  obtain ⟨k, hk, hr⟩ := through_transform_run FramedSeed.machine fields [] [index] index 0 word word
    (spare+2) (spare+1) left right a ht
  exact ⟨k, by simp only [saveRuntime]; omega, by simpa only [List.append_nil] using hr⟩

def savePolynomial : Polynomial := [8,4]

theorem saveRuntime_le (fields : List Nat) (index written n : Nat) (h : fields.sum+fields.length+index+written ≤ n) :
    saveRuntime fields index written ≤ savePolynomial.eval n := by
  simp only [saveRuntime, savePolynomial, Polynomial.eval]
  omega

def lookup (fields : List Nat) (source : Nat) : Nat := (fields[source]?).getD 0
def access (n : Nat) (source : Fin n) := add source.val (n-(source.val+1))
def accessRuntime (fields : List Nat) (source index written : Nat) : Nat :=
  runtime (fields.take source) (fields.drop (source+1)) (lookup fields source) index written

theorem split_lookup (fields : List Nat) (source : Nat) (h : source < fields.length) :
    fields.take source ++ lookup fields source :: fields.drop (source+1) = fields := by
  have hs := List.take_append_drop source fields
  rw [List.drop_eq_getElem_cons h] at hs
  simpa only [lookup, List.getElem?_eq_getElem h, Option.getD_some] using hs

theorem lookup_le_sum (fields : List Nat) (source : Nat) : lookup fields source ≤ fields.sum := by
  induction fields generalizing source with
  | nil => simp [lookup]
  | cons count fields ih =>
      cases source with
      | zero => simp [lookup]
      | succ source =>
          have hh := ih source
          simpa only [lookup, List.getElem?_cons_succ, List.sum_cons] using Nat.le_trans hh (Nat.le_add_left _ _)

theorem access_run (fields : List Nat) (source : Fin n) (index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) (hlen : fields.length = n) :
    ∃ k, k ≤ accessRuntime fields source.val index word.length ∧
      steps (access n source) ⟨.running (access n source).start,
        tape fields index word (lookup fields source.val+spare+1) left right⟩ k =
        ⟨.halted .accept,tape fields (index+lookup fields source.val) word (spare+1) left right⟩ := by
  have hi : source.val < fields.length := by omega
  have hs := split_lookup fields source.val hi
  have hb : (fields.take source.val).length = source.val := List.length_take_of_le (by omega)
  have ha : (fields.drop (source.val+1)).length = n-(source.val+1) := by simp only [List.length_drop, hlen]
  have go (before after : List Nat) (b a : Nat) (hb : before.length = b) (ha : after.length = a) :
      ∃ k, k ≤ runtime before after (lookup fields source.val) index word.length ∧
        steps (add b a) ⟨.running (add b a).start,
          tape (before ++ lookup fields source.val :: after) index word (lookup fields source.val+spare+1) left right⟩ k =
          ⟨.halted .accept,tape (before ++ lookup fields source.val :: after)
            (index+lookup fields source.val) word (spare+1) left right⟩ := by
    subst b a
    exact add_run before after (lookup fields source.val) index word spare left right
  simpa only [hs] using go (fields.take source.val) (fields.drop (source.val+1))
    source.val (n-(source.val+1)) hb ha

theorem accessRuntime_le (fields : List Nat) (source index written limit : Nat)
    (hs : source < fields.length) (h : fields.sum+fields.length+index+written ≤ limit) :
    accessRuntime fields source index written ≤ polynomial.eval limit := by
  have he := split_lookup fields source hs
  have hsum := congrArg List.sum he
  have hlen := congrArg List.length he
  simp only [List.sum_append_nat, List.sum_cons] at hsum
  simp only [List.length_append, List.length_cons] at hlen
  apply runtime_le
  omega

end PNP.TM.UnaryFieldArithmetic
