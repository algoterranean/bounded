import PNP.Intuitionistic.FrameCellStep
import PNP.TM.RemoteMultiply

/-! Generate every unchanged-cell constraint between two tableau rows. The
width is a unary register, consumed by the physical counted controller while
the three literal indices advance on tape. -/
namespace PNP.Intuitionistic.SATArithmetic.FrameSourceLoop

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def machine : TM 1129 := FramedFor.controller FrameCellStep.machine

def bits (head before after : Nat) : Nat → BitString
  | 0 => []
  | count+1 => FrameCellSource.bits head before after ++ bits (head+1) (before+4) (after+4) count

theorem bits_add (head before after a b : Nat) :
    bits head before after (a+b) = bits head before after a ++ bits (head+a) (before+4*a) (after+4*a) b := by
  induction a generalizing head before after with
  | zero => simp [bits]
  | succ a ih =>
      rw [show a+1+b = (a+b)+1 by omega, bits, ih, bits]
      simp only [Nat.mul_add, Nat.mul_one, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem bits_succ_last (head before after count : Nat) :
    bits head before after (count+1) = bits head before after count ++
      FrameCellSource.bits (head+count) (before+4*count) (after+4*count) := by
  rw [bits_add, bits, bits, List.append_nil]

theorem bits_length_mono (head before after a b : Nat) (h : a ≤ b) :
    (bits head before after a).length ≤ (bits head before after b).length := by
  rw [show b = a+(b-a) by omega, bits_add, List.length_append]
  omega

theorem source_eq (head before after count : Nat) (rest : LocalConstraints.System) :
    bits head before after count ++ SystemWriter.source rest =
      SystemWriter.source (((List.range count).flatMap fun i => TableauStep.symbols.map fun s =>
        TableauStep.frame (head+i) (before+4*i+Encoding.encodeSymbol s) (after+4*i+Encoding.encodeSymbol s)) ++ rest) := by
  induction count generalizing head before after with
  | zero => rfl
  | succ count ih =>
      rw [bits, List.append_assoc, ih, FrameCellSource.source_eq]
      simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.append_assoc, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem frames_source (old next states width : Nat) (rest : LocalConstraints.System) :
    bits (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
      (TableauRow.cellBase next states width 0) width ++ SystemWriter.source rest =
        SystemWriter.source (TableauStep.frames old next states width ++ rest) := by
  simpa only [TableauStep.frames, TableauRow.cellBase, Nat.mul_zero, Nat.add_zero] using
    source_eq (TableauRow.headBase old states) (TableauRow.headBase old states+width)
      (TableauRow.headBase next states+width) width rest

theorem bits_length_le (head before after count limit : Nat) (h : head+before+after+9*count ≤ limit) :
    (bits head before after count).length ≤ count*(8*limit+120) := by
  induction count generalizing head before after with
  | zero => simp [bits]
  | succ count ih =>
      have hr := ih (head+1) (before+4) (after+4) (by omega)
      simp only [bits, List.length_append, FrameCellSource.bits_length, Nat.add_mul, Nat.one_mul]
      omega

def space (head before after count : Nat) : Nat := (bits head before after count).length+9*count

theorem space_succ (head before after count : Nat) :
    space head before after (count+1) = space head before after count +
      FrameCellStep.space (head+count) (before+4*count) (after+4*count) := by
  simp only [space, bits_succ_last, List.length_append, FrameCellStep.space_eq]
  omega

theorem space_mono (head before after a b : Nat) (h : a ≤ b) :
    space head before after a ≤ space head before after b := by
  have hl := bits_length_mono head before after a b h
  simp only [space]
  omega

def measure (head before after count written : Nat) : Nat :=
  head+before+after+9*count+written+(bits head before after count).length+1
def runtime (head before after count written : Nat) : Nat :=
  count*(FrameCellStep.polynomial.eval (measure head before after count written)+2*count+4)+2

theorem run (count head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime head before after count word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape count head before after word (space head before after count+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape (head+count) (before+4*count) (after+4*count)
          (word ++ bits head before after count) (spare+1) (innerFrame count left) right⟩ := by
  let cap := space head before after count
  let data := fun i => RemoteAdd.suffix (head+i) [] 0 (RemoteAdd.suffix (before+4*i) [] 0
    (RemoteAdd.suffix (after+4*i) (word ++ bits head before after i) (cap-space head before after i+spare+1) right))
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run FrameCellStep.machine data count
    (FrameCellStep.polynomial.eval (measure head before after count word.length)) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := FrameCellStep.run (head+i) (before+4*i) (after+4*i)
        (word ++ bits head before after i) (cap-space head before after (i+1)+spare) frame right
      have hl := bits_length_mono head before after i count (by omega)
      have hb := FrameCellStep.runtime_le (head+i) (before+4*i) (after+4*i) (word ++ bits head before after i).length
        (measure head before after count word.length) (by simp only [measure, List.length_append]; omega)
      have hs := space_succ head before after i
      have hm := space_mono head before after (i+1) count (by omega)
      have hc : FrameCellStep.space (head+i) (before+4*i) (after+4*i)+(cap-space head before after (i+1)+spare)+1 =
          cap-space head before after i+spare+1 := by simp only [cap] at *; omega
      rw [hc] at ht
      have hbefore : before+4*i+4 = before+4*(i+1) := by omega
      have hafter : after+4*i+4 = after+4*(i+1) := by omega
      rw [hbefore, hafter, Nat.add_assoc head i 1] at ht
      refine ⟨j, Nat.le_trans hj hb, ?_⟩
      simpa only [data, FramedSourceLoop.marked, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape,
        bits_succ_last, List.map_nil, List.replicate_zero, List.nil_append, List.append_assoc] using ht)
  refine ⟨k, hk, ?_⟩
  simpa only [machine, data, cap, space, bits, RemoteMultiply.inputTape, FramedSourceLoop.inputTape,
    FramedSourceLoop.marked, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, Nat.mul_zero,
    Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, List.length_nil, List.append_nil,
    List.map_nil, List.replicate_zero, List.nil_append] using hr

def sizePolynomial : Polynomial := [1,129,72]

theorem sizePolynomial_eval (n : Nat) : sizePolynomial.eval n = 72*n*n+129*n+1 := by
  simp [sizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem measure_le (head before after count written n : Nat) (h : head+before+after+count+written ≤ n) :
    measure head before after count written ≤ sizePolynomial.eval n := by
  have hl := bits_length_le head before after count (9*n) (by omega)
  have hm := Nat.mul_le_mul_right (8*(9*n)+120) (show count ≤ n by omega)
  have he : n*(8*(9*n)+120) = 72*n*n+120*n := by
    simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  rw [he] at hm
  rw [measure, sizePolynomial_eval]
  omega

def polynomial : Polynomial := 2 :: Polynomial.add (Polynomial.compose FrameCellStep.polynomial sizePolynomial) [4,2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n*(FrameCellStep.polynomial.eval (sizePolynomial.eval n)+2*n+4)+2 := by
  simp [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem runtime_le (head before after count written n : Nat) (h : head+before+after+count+written ≤ n) :
    runtime head before after count written ≤ polynomial.eval n := by
  have hm := Polynomial.eval_mono FrameCellStep.polynomial (measure_le head before after count written n h)
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show FrameCellStep.polynomial.eval (measure head before after count written)+2*count+4 ≤
      FrameCellStep.polynomial.eval (sizePolynomial.eval n)+2*n+4 by omega)
  rw [runtime, polynomial_eval]
  omega

theorem space_le (head before after count written n : Nat) (h : head+before+after+count+written ≤ n) :
    space head before after count ≤ sizePolynomial.eval n := by
  have hm := measure_le head before after count written n h
  simp only [space, measure] at *
  omega

theorem run_blank_tail (count head before after : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime head before after count word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteMultiply.inputTape count head before after word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape (head+count) (before+4*count) (after+4*count) (word ++ bits head before after count) 0
          (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run count head before after word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteMultiply.input_blank_tail _ _ _ _ _ (space head before after count+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

theorem frames_run (old next states width : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
      (TableauRow.cellBase next states width 0) width word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape width (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
          (TableauRow.cellBase next states width 0) word
          (space (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
            (TableauRow.cellBase next states width 0) width+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape (TableauRow.headBase old states+width)
          (TableauRow.endBase old states width) (TableauRow.endBase next states width)
          (word ++ bits (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
            (TableauRow.cellBase next states width 0) width) (spare+1) (innerFrame width left) right⟩ := by
  have ho : TableauRow.cellBase old states width 0+4*width = TableauRow.endBase old states width := by
    simp only [TableauRow.cellBase, TableauRow.headBase, TableauRow.endBase]; omega
  have hn : TableauRow.cellBase next states width 0+4*width = TableauRow.endBase next states width := by
    simp only [TableauRow.cellBase, TableauRow.headBase, TableauRow.endBase]; omega
  simpa only [ho, hn] using run width (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
    (TableauRow.cellBase next states width 0) word spare left right

def rowPolynomial : Polynomial := Polynomial.compose polynomial [6,3]

theorem framesRuntime_le (old next states width written n : Nat) (h : old+next+states+width+written ≤ n) :
    runtime (TableauRow.headBase old states) (TableauRow.cellBase old states width 0)
      (TableauRow.cellBase next states width 0) width written ≤ rowPolynomial.eval n := by
  rw [rowPolynomial, Polynomial.eval_compose]
  apply runtime_le
  simp only [TableauRow.headBase, TableauRow.cellBase, Polynomial.eval]
  omega

end PNP.Intuitionistic.SATArithmetic.FrameSourceLoop
