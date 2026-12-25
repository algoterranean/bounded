import PNP.Intuitionistic.OneHotSourceStep
import PNP.Complexity.TableauRow

/-! Generate the four-symbol one-hot fields for a consecutive interval of
tableau cells. The cell count is an outer unary loop; every field advances
the physical base by four. No list of configurations is enumerated. -/

namespace PNP.Intuitionistic.SATArithmetic.CellFieldSource

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def machine : TM 266 := FramedFor.controller OneHotSourceStep.machine

def bits (base : Nat) : Nat → BitString
  | 0 => []
  | count + 1 => OneHotSourceWriter.bits 3 base ++ bits (base + 4) count

theorem bits_add (base a b : Nat) :
    bits base (a + b) = bits base a ++ bits (base + 4 * a) b := by
  induction a generalizing base with
  | zero => simp [bits]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, bits, ih, bits]
      simp only [Nat.mul_add, Nat.mul_one, List.append_assoc, Nat.add_assoc, Nat.add_comm]

theorem bits_succ_last (base count : Nat) :
    bits base (count + 1) = bits base count ++ OneHotSourceWriter.bits 3 (base + 4 * count) := by
  rw [bits_add, bits, bits, List.append_nil]

theorem bits_length_mono (base a b : Nat) (h : a ≤ b) : (bits base a).length ≤ (bits base b).length := by
  rw [show b = a + (b - a) by omega, bits_add, List.length_append]
  omega

theorem source_eq (base count : Nat) (rest : LocalConstraints.System) :
    bits base count ++ SystemWriter.source rest =
      SystemWriter.source (((List.range count).map fun i => OneHot.field (base + 4 * i) 4) ++ rest) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
      rw [bits, List.append_assoc, ih, OneHotSourceWriter.source_cons]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        List.cons_append, Nat.mul_zero, Nat.add_zero, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one,
        Nat.add_assoc, Nat.add_comm]

theorem row_cells_source (base states width : Nat) (rest : LocalConstraints.System) :
    bits (TableauRow.headBase base states + width) width ++ SystemWriter.source rest =
      SystemWriter.source (((List.range width).map fun i => OneHot.field (TableauRow.cellBase base states width i) 4) ++ rest) :=
  source_eq (TableauRow.headBase base states + width) width rest

theorem field_length (base : Nat) : (OneHotSourceWriter.bits 3 base).length = 16 * base + 83 := by
  simp only [OneHotSourceWriter.bits, OneHotFieldWriter.bits, OneHotPatternWriter.bits,
    OneHotPatternWriter.prefixBits, OneHotPatternWriter.pivotBits, OneHotPatternWriter.suffixBits,
    LiteralInterval.bits_succ, LiteralInterval.bits_zero, List.length_append, List.length_cons, List.length_nil,
    CNFEncoding.literal_length]
  omega

theorem bits_length_le (base count limit : Nat) (h : base + 4 * count ≤ limit) :
    (bits base count).length ≤ count * (16 * limit + 83) := by
  induction count generalizing base with
  | zero => simp [bits]
  | succ count ih =>
      have hr := ih (base + 4) (by omega)
      simp only [bits, List.length_append, field_length, Nat.add_mul, Nat.one_mul]
      omega

def space (base count : Nat) : Nat := (bits base count).length + 20 * count

theorem space_succ (base count : Nat) :
    space base (count + 1) = space base count + OneHotSourceStep.space 3 (base + 4 * count) := by
  simp only [space, bits_succ_last, List.length_append, OneHotSourceStep.space_eq,
    OneHotFieldWriter.freed_eq, Nat.zero_add]
  omega

theorem space_mono (base a b : Nat) (h : a ≤ b) : space base a ≤ space base b := by
  have hl := bits_length_mono base a b h
  simp only [space]
  omega

def measure (base count written : Nat) : Nat := base + 4 * count + written + (bits base count).length + 4
def runtime (base count written : Nat) : Nat :=
  count * (OneHotSourceStep.polynomial.eval (measure base count written) + 2 * count + 4) + 2

theorem run (count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base count word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape count 0 3 base word (space base count + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 3 (base + 4 * count) (word ++ bits base count)
          (spare + 16 * count + 1) (innerFrame count left) right⟩ := by
  let cap := space base count
  let data := fun i => RemoteAdd.suffix 0 [] 0 (RemoteAdd.suffix 3 [] 0
    (RemoteAdd.suffix (base + 4 * i) (word ++ bits base i) (cap - space base i + spare + 16 * i + 1) right))
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run OneHotSourceStep.machine data count
    (OneHotSourceStep.polynomial.eval (measure base count word.length)) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := OneHotSourceStep.run 3 (base + 4 * i) (word ++ bits base i)
        (cap - space base (i + 1) + spare + 16 * i) frame right
      have hl := bits_length_mono base i count (by omega)
      have hb := OneHotSourceStep.runtime_le 3 (base + 4 * i) (word ++ bits base i).length
        (measure base count word.length) (by simp only [measure, List.length_append]; omega)
      have hs := space_succ base i
      have hm := space_mono base (i + 1) count (by omega)
      have hc : OneHotSourceStep.space 3 (base + 4 * i) + (cap - space base (i + 1) + spare + 16 * i) + 1 =
          cap - space base i + spare + 16 * i + 1 := by simp only [cap] at *; omega
      rw [hc] at ht
      rw [show OneHotFieldWriter.freed 0 3 = 16 by decide] at ht
      have hindex : base + 4 * i + 3 + 1 = base + 4 * (i + 1) := by omega
      have hnext : cap - space base (i + 1) + spare + 16 * i + 16 + 1 =
          cap - space base (i + 1) + spare + 16 * (i + 1) + 1 := by omega
      rw [hindex, hnext] at ht
      refine ⟨j, Nat.le_trans hj hb, ?_⟩
      simpa only [data, FramedSourceLoop.marked, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape,
        bits_succ_last, List.map_nil, List.replicate_zero, List.nil_append, List.append_assoc] using ht)
  refine ⟨k, hk, ?_⟩
  simpa only [machine, data, cap, space, bits, RemoteMultiply.inputTape, FramedSourceLoop.inputTape,
    FramedSourceLoop.marked, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, Nat.mul_zero,
    Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, List.length_nil, List.append_nil,
    List.map_nil, List.replicate_zero, List.nil_append] using hr

theorem row_cells_run (base states width : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime (TableauRow.headBase base states + width) width word.length ∧
      steps machine ⟨.running machine.start,
        RemoteMultiply.inputTape width 0 3 (TableauRow.headBase base states + width) word
          (space (TableauRow.headBase base states + width) width + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 3 (TableauRow.endBase base states width)
          (word ++ bits (TableauRow.headBase base states + width) width)
          (spare + 16 * width + 1) (innerFrame width left) right⟩ := by
  have he : TableauRow.headBase base states + width + 4 * width = TableauRow.endBase base states width := by
    simp only [TableauRow.headBase, TableauRow.endBase]
    omega
  simpa only [he] using run width (TableauRow.headBase base states + width) word spare left right

def sizePolynomial : Polynomial := [4, 87, 64]

theorem sizePolynomial_eval (n : Nat) : sizePolynomial.eval n = 64 * n * n + 87 * n + 4 := by
  simp [sizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem measure_le (base count written n : Nat) (h : base + count + written ≤ n) :
    measure base count written ≤ sizePolynomial.eval n := by
  have hl := bits_length_le base count (4 * n) (by omega)
  have hm := Nat.mul_le_mul_right (16 * (4 * n) + 83) (show count ≤ n by omega)
  have he : n * (16 * (4 * n) + 83) = 64 * n * n + 83 * n := by
    simp [Nat.mul_add, Nat.mul_comm, Nat.mul_assoc]
  rw [he] at hm
  rw [measure, sizePolynomial_eval]
  omega

def polynomial : Polynomial := 2 :: Polynomial.add (Polynomial.compose OneHotSourceStep.polynomial sizePolynomial) [4, 2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n * (OneHotSourceStep.polynomial.eval (sizePolynomial.eval n) + 2 * n + 4) + 2 := by
  simp [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem runtime_le (base count written n : Nat) (h : base + count + written ≤ n) :
    runtime base count written ≤ polynomial.eval n := by
  have hm := Polynomial.eval_mono OneHotSourceStep.polynomial (measure_le base count written n h)
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show OneHotSourceStep.polynomial.eval (measure base count written) + 2 * count + 4 ≤
      OneHotSourceStep.polynomial.eval (sizePolynomial.eval n) + 2 * n + 4 by omega)
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (count base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base count word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteMultiply.inputTape count 0 3 base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape 0 3 (base + 4 * count) (word ++ bits base count) 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteMultiply.input_blank_tail _ _ _ _ _ (space base count + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.CellFieldSource
