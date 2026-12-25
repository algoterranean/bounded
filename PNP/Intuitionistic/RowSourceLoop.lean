import PNP.Intuitionistic.RowSourceCycle
import PNP.Complexity.TableauHistory

/-! A tape-controlled loop emits every valid-row constraint in a bounded
history. The row count, state count, width and changing base remain tape data. -/

namespace PNP.Intuitionistic.SATArithmetic.RowSourceLoop

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def machine : TM 1112 := FramedFor.controller RowSourceCycle.machine
def stride (states remaining : Nat) : Nat := TableauHistory.rowWidth states (remaining + 1)
def bits (base states remaining : Nat) : Nat → BitString
  | 0 => []
  | count + 1 => RowSourceWriter.bits base states remaining ++ bits (base + stride states remaining) states remaining count

theorem bits_add (base states remaining a b : Nat) :
    bits base states remaining (a + b) = bits base states remaining a ++
      bits (base + stride states remaining * a) states remaining b := by
  induction a generalizing base with
  | zero => simp [bits]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, bits, ih, bits]
      simp only [Nat.mul_add, Nat.mul_one, List.append_assoc, Nat.add_assoc, Nat.add_comm]

theorem bits_succ_last (base states remaining count : Nat) :
    bits base states remaining (count + 1) = bits base states remaining count ++
      RowSourceWriter.bits (base + stride states remaining * count) states remaining := by
  rw [bits_add, bits, bits, List.append_nil]

theorem bits_length_mono (base states remaining a b : Nat) (h : a ≤ b) :
    (bits base states remaining a).length ≤ (bits base states remaining b).length := by
  rw [show b = a + (b - a) by omega, bits_add, List.length_append]
  omega

theorem source_eq (base states remaining count : Nat) (rest : LocalConstraints.System) :
    bits base states remaining count ++ SystemWriter.source rest =
      SystemWriter.source (((List.range count).flatMap fun i =>
        TableauRow.constraints (base + stride states remaining * i) states (remaining + 1)) ++ rest) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
      rw [bits, List.append_assoc, ih, RowSourceWriter.source_eq]
      simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        Nat.mul_zero, Nat.add_zero, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one,
        List.append_assoc, Nat.add_assoc, Nat.add_comm]

theorem rows_source (states remaining clock : Nat) (rest : LocalConstraints.System) :
    bits 0 states remaining (clock + 1) ++ SystemWriter.source rest =
      SystemWriter.source (TableauHistory.rows states (remaining + 1) clock ++ rest) := by
  simpa only [TableauHistory.rows, TableauHistory.base, stride, Nat.zero_add, Nat.mul_comm]
    using source_eq 0 states remaining (clock + 1) rest

theorem bits_length_le (base states remaining count limit : Nat)
    (h : base + stride states remaining * count + states + remaining + 1 ≤ limit) :
    (bits base states remaining count).length ≤ count * RowSourceWriter.outputPolynomial.eval limit := by
  induction count generalizing base with
  | zero => simp [bits]
  | succ count ih =>
      have hs := RowSourceWriter.bits_length_le base states remaining limit (by omega)
      have hi := ih (base + stride states remaining) (by
        simp only [Nat.mul_add, Nat.mul_one] at h; omega)
      simp only [bits, List.length_append, Nat.add_mul, Nat.one_mul]
      omega

def overhead (states remaining : Nat) : Nat :=
  OneHotFieldWriter.freed 0 (states + 1) + OneHotFieldWriter.freed 0 remaining +
    2 * states + 22 * (remaining + 1) + 6
def space (base states remaining count : Nat) : Nat :=
  (bits base states remaining count).length + count * overhead states remaining

theorem cycle_space (base states remaining : Nat) :
    RowSourceCycle.space base states remaining = (RowSourceWriter.bits base states remaining).length + overhead states remaining := by
  rw [RowSourceCycle.space, RowSourceWriter.space_eq, overhead]
  omega

theorem space_succ (base states remaining count : Nat) :
    space base states remaining (count + 1) = space base states remaining count +
      RowSourceCycle.space (base + stride states remaining * count) states remaining := by
  simp only [space, bits_succ_last, List.length_append, Nat.add_mul, Nat.one_mul, cycle_space]
  omega

theorem space_mono (base states remaining a b : Nat) (h : a ≤ b) :
    space base states remaining a ≤ space base states remaining b := by
  have hl := bits_length_mono base states remaining a b h
  have hm := Nat.mul_le_mul_right (overhead states remaining) h
  simp only [space]
  omega

def measure (base states remaining count written : Nat) : Nat :=
  base + stride states remaining * count + states + remaining + written +
    (bits base states remaining count).length + 1
def runtime (base states remaining count written : Nat) : Nat :=
  count * (RowSourceCycle.polynomial.eval (measure base states remaining count written) + 2 * count + 4) + 2
def inputTape (base states remaining count : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  FramedSourceLoop.inputTape count (RemoteAdd.suffix (states + 1) [] 0
    (RowStateLoad.data (remaining + 1) 3 base word capacity right)) left

theorem run (base states remaining count : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base states remaining count word.length ∧
      steps machine ⟨.running machine.start,
        inputTape base states remaining count word (space base states remaining count + spare + 1) left right⟩ k =
        ⟨.halted .accept, RowStateLoad.inputTape (states + 1) (remaining + 1) 3
          (base + stride states remaining * count) (word ++ bits base states remaining count)
          (spare + count * RowSourceCycle.freed states remaining + 1) (innerFrame count left) right⟩ := by
  let cap := space base states remaining count
  let data := fun i => RemoteAdd.suffix (states + 1) [] 0
    (RowStateLoad.data (remaining + 1) 3 (base + stride states remaining * i) (word ++ bits base states remaining i)
      (cap - space base states remaining i + spare + i * RowSourceCycle.freed states remaining + 1) right)
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run RowSourceCycle.machine data count
    (RowSourceCycle.polynomial.eval (measure base states remaining count word.length)) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := RowSourceCycle.run (base + stride states remaining * i) states remaining
        (word ++ bits base states remaining i)
        (cap - space base states remaining (i + 1) + spare + i * RowSourceCycle.freed states remaining) frame right
      have hl := bits_length_mono base states remaining i count (by omega)
      have hm := Nat.mul_le_mul_left (stride states remaining) (show i ≤ count by omega)
      have hb := RowSourceCycle.runtime_le (base + stride states remaining * i) states remaining
        (word ++ bits base states remaining i).length (measure base states remaining count word.length)
        (by simp only [measure, List.length_append]; omega)
      have hs := space_succ base states remaining i
      have hc := space_mono base states remaining (i + 1) count (by omega)
      have hcap : RowSourceCycle.space (base + stride states remaining * i) states remaining +
          (cap - space base states remaining (i + 1) + spare + i * RowSourceCycle.freed states remaining) + 1 =
          cap - space base states remaining i + spare + i * RowSourceCycle.freed states remaining + 1 := by
        simp only [cap] at *; omega
      rw [hcap] at ht
      have hbase : TableauRow.endBase (base + stride states remaining * i) states (remaining + 1) =
          base + stride states remaining * (i + 1) := by
        simp only [TableauRow.endBase, Nat.mul_add, Nat.mul_one, stride, TableauHistory.rowWidth]
        omega
      rw [hbase] at ht
      refine ⟨j, Nat.le_trans hj hb, ?_⟩
      simpa only [data, RowStateLoad.inputTape, FramedSourceLoop.marked, FramedSourceLoop.inputTape,
        RemoteAdd.suffix, bits_succ_last, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
        List.map_nil, List.replicate_zero, List.nil_append, List.append_assoc] using ht)
  refine ⟨k, hk, ?_⟩
  simpa only [machine, inputTape, data, cap, space, bits, RowStateLoad.inputTape,
    FramedSourceLoop.inputTape, FramedSourceLoop.marked, RemoteAdd.suffix,
    Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, Nat.sub_self, Nat.zero_add,
    List.length_nil, List.append_nil, List.map_nil, List.replicate_zero, List.nil_append] using hr

def dimensionPolynomial : Polynomial := [7, 8, 5]
def sizePolynomial : Polynomial := Polynomial.add dimensionPolynomial
  (0 :: Polynomial.compose RowSourceWriter.outputPolynomial dimensionPolynomial)

theorem dimensionPolynomial_eval (n : Nat) : dimensionPolynomial.eval n = 5 * n * n + 8 * n + 7 := by
  simp [dimensionPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem sizePolynomial_eval (n : Nat) :
    sizePolynomial.eval n = dimensionPolynomial.eval n + n * RowSourceWriter.outputPolynomial.eval (dimensionPolynomial.eval n) := by
  simp only [sizePolynomial, Polynomial.eval_add, Polynomial.eval, Polynomial.eval_compose, Nat.zero_add]

theorem measure_le (base states remaining count written n : Nat)
    (h : base + states + remaining + count + written + 1 ≤ n) :
    measure base states remaining count written ≤ sizePolynomial.eval n := by
  have hs : stride states remaining ≤ 5 * n + 7 := by
    simp only [stride, TableauHistory.rowWidth]; omega
  have hm := Nat.mul_le_mul hs (show count ≤ n by omega)
  have he : (5 * n + 7) * n = 5 * n * n + 7 * n := by rw [Nat.add_mul]
  rw [he] at hm
  have hd : base + stride states remaining * count + states + remaining + written + 1 ≤ dimensionPolynomial.eval n := by
    rw [dimensionPolynomial_eval]; omega
  have hl := bits_length_le base states remaining count (dimensionPolynomial.eval n) (by omega)
  have hp := Nat.mul_le_mul_right (RowSourceWriter.outputPolynomial.eval (dimensionPolynomial.eval n))
    (show count ≤ n by omega)
  rw [measure, sizePolynomial_eval]
  omega

def polynomial : Polynomial := 2 :: Polynomial.add (Polynomial.compose RowSourceCycle.polynomial sizePolynomial) [4, 2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = n * (RowSourceCycle.polynomial.eval (sizePolynomial.eval n) + 2 * n + 4) + 2 := by
  simp [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem runtime_le (base states remaining count written n : Nat)
    (h : base + states + remaining + count + written + 1 ≤ n) :
    runtime base states remaining count written ≤ polynomial.eval n := by
  have hm := Polynomial.eval_mono RowSourceCycle.polynomial (measure_le base states remaining count written n h)
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show RowSourceCycle.polynomial.eval (measure base states remaining count written) + 2 * count + 4 ≤
      RowSourceCycle.polynomial.eval (sizePolynomial.eval n) + 2 * n + 4 by omega)
  rw [runtime, polynomial_eval]
  omega

theorem input_blank_tail (base states remaining count : Nat) (word : BitString) (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape base states remaining count word capacity left []) (inputTape base states remaining count word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (List.replicate count .one ++ .mark :: (List.replicate (states + 1) .one ++ .mark ::
    (List.replicate (remaining + 1) .one ++ .mark :: .mark :: (List.replicate 3 .one ++ .mark ::
      (List.replicate base .one ++ .mark :: word.map bitToSymbol))))) capacity
  simpa [inputTape, RowStateLoad.data, RemoteAdd.suffix, FramedSourceLoop.inputTape, SegmentScan.fromRight, List.append_assoc] using ht

theorem run_blank_tail (base states remaining count : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base states remaining count word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape base states remaining count word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RowStateLoad.inputTape (states + 1) (remaining + 1) 3
          (base + stride states remaining * count) (word ++ bits base states remaining count) 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run base states remaining count word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail _ _ _ _ _ (space base states remaining count + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RowStateLoad.input_blank_tail _ _ _ _ _ _ _)⟩

theorem rows_run (states remaining clock : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime 0 states remaining (clock + 1) word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape 0 states remaining (clock + 1) word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RowStateLoad.inputTape (states + 1) (remaining + 1) 3
          (TableauHistory.variables states (remaining + 1) clock)
          (word ++ bits 0 states remaining (clock + 1)) 0 (innerFrame (clock + 1) left) []) := by
  simpa only [stride, TableauHistory.variables, Nat.zero_add, Nat.mul_comm]
    using run_blank_tail 0 states remaining (clock + 1) word left

end PNP.Intuitionistic.SATArithmetic.RowSourceLoop
