import PNP.Intuitionistic.BitLiteralStream
import PNP.Intuitionistic.SystemWriter
import PNP.Complexity.TableauHistory

/-! Emit a single alternative fixing consecutive variables to a supplied
binary row. Initial tableau rows and the final acceptance literal are exact
instances. Constructing the initial row word from raw input remains separate. -/

namespace PNP.Intuitionistic.SATArithmetic.PinnedRowSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def inputTape (values : BitString) (base : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  BinarySpan.tape values (RemoteAdd.suffix base word capacity right) left
def headerTail : TM 7 := seq (FramedOutput.bit false) BinarySpan.outward
def header : TM 9 := seq BinarySpan.inward headerTail
def enter : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, .mark, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩
def begin : TM 10 := seq header enter
def footer : TM 20 := seq (pair false false) (pair true true)
def writeTerm : TM 97 := seq BitLiteralStream.machine footer
def machine : TM 107 := seq begin writeTerm

def bits (base : Nat) (values : BitString) : BitString :=
  false :: (BitLiteralStream.bits base values ++ [false, false, true, true])
def space (base : Nat) (values : BitString) : Nat := BitLiteralStream.space base values + 5
def runtime (base : Nat) (values : BitString) (written : Nat) : Nat :=
  BitLiteralStream.runtime base values (written + 1) + 10 * base + 10 * values.length +
    10 * written + 8 * (BitLiteralStream.bits base values).length + 50

theorem source_eq (base : Nat) (values : BitString) (rest : LocalConstraints.System) :
    bits base values ++ SystemWriter.source rest =
      SystemWriter.source ([BitLiteralStream.literals base values] :: rest) := by
  simp [bits, BitLiteralStream.bits, SystemWriter.source, CNFEncoding.clauses, List.append_assoc]

theorem begin_run (values : BitString) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * values.length + 2 * base + 2 * word.length + 10 ∧
      steps begin ⟨.running begin.start, inputTape values base word (spare + 1) left right⟩ k =
        ⟨.halted .accept, BitLiteralStream.cursor values base (word ++ [false]) spare (.mark :: left) right⟩ := by
  let output := word ++ [false]
  have he : steps enter ⟨.running enter.start, inputTape values base output spare left right⟩ 1 =
      ⟨.halted .accept, BitLiteralStream.cursor values base output spare (.mark :: left) right⟩ := by
    cases values <;> rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs (FramedOutput.bit false) BinarySpan.outward _ _ _
    (2 * base + 2 * word.length + 5) (values.length + 2) .accept
    (bit_run false base word spare (BinarySpan.frame values left) right)
    (BinarySpan.outward_run values (RemoteAdd.suffix base output spare right) left)
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs BinarySpan.inward headerTail _ _ _ (values.length + 2) a .accept
    (BinarySpan.inward_run values (RemoteAdd.suffix base word (spare + 1) right) left) ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs header enter _ _ _ b 1 .accept hu he
  exact ⟨k, by omega, hr⟩

theorem footer_run (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 8 * base + 8 * word.length + 32 ∧
      steps footer ⟨.running footer.start, layout base word (spare + 4) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ [false, false, true, true]) spare left right⟩ := by
  obtain ⟨a, ha, ht⟩ := pair_run false false base word (spare + 2) left right
  obtain ⟨b, hb, hu⟩ := pair_run true true base (word ++ [false, false]) spare left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (pair false false) (pair true true) _ _ _ a b .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hb; omega
  · simpa only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using hr

theorem run (values : BitString) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base values word.length ∧
      steps machine ⟨.running machine.start, inputTape values base word (space base values + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (base + values.length) (word ++ bits base values) (spare + 1)
          (BinarySpan.frame values left) right⟩ := by
  let tagged := word ++ [false]
  let body := tagged ++ BitLiteralStream.bits base values
  obtain ⟨a, ha, ht⟩ := footer_run (base + values.length) body (spare + 1) (BinarySpan.frame values left) right
  obtain ⟨b, hb, hu⟩ := BitLiteralStream.run values base tagged (spare + 4) (.mark :: left) right
  have hc : spare + 4 + 1 = spare + 1 + 4 := by omega
  rw [hc] at hu
  obtain ⟨c, hcb, hv⟩ := seq_bounded_runs BitLiteralStream.machine footer _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := begin_run values base word (BitLiteralStream.space base values + (spare + 4) + 1) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs begin writeTerm _ _ _ d c .accept hw hv
  refine ⟨k, ?_, ?_⟩
  · simp only [tagged, body, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ha hb
    simp only [runtime]
    omega
  · have hin : BitLiteralStream.space base values + (spare + 4) + 1 + 1 = space base values + spare + 1 := by
      simp only [space]; omega
    rw [hin] at hr
    simpa only [body, tagged, bits, List.append_assoc, List.cons_append, List.nil_append] using hr

def polynomial : Polynomial := Polynomial.add (Polynomial.compose BitLiteralStream.polynomial [1, 1]) [50, 34, 8]

theorem runtime_le (values : BitString) (base written n : Nat) (h : base + values.length + written ≤ n) :
    runtime base values written ≤ polynomial.eval n := by
  have hr := BitLiteralStream.runtime_le values base (written + 1) (n + 1) (by omega)
  have hl := BitLiteralStream.bits_length_le values base
  have hm := Nat.mul_le_mul (show values.length ≤ n by omega) (show base + values.length + 3 ≤ n + 3 by omega)
  have he : n * (n + 3) = n * n + 3 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hm
  have hp : Polynomial.eval [50, 34, 8] n = 8 * (n * n) + 34 * n + 50 := by
    simp [Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc, Nat.add_comm]
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_compose, hp]
  have hs : Polynomial.eval [1, 1] n = n + 1 := by simp [Polynomial.eval, Nat.add_comm]
  rw [hs, runtime]
  omega

theorem input_blank_tail (values : BitString) (base : Nat) (word : BitString) (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape values base word capacity left []) (inputTape values base word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (values.map bitToSymbol ++ .mark ::
    (List.replicate base .one ++ .mark :: word.map bitToSymbol)) capacity
  simpa [inputTape, BinarySpan.tape, RemoteAdd.suffix, FramedSourceLoop.marked, fromRight, List.append_assoc] using ht

theorem run_blank_tail (values : BitString) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base values word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape values base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (base + values.length) (word ++ bits base values) 0 (BinarySpan.frame values left) []) := by
  obtain ⟨k, hk, ht⟩ := run values base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail _ _ _ (space base values + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

def values (width : Nat) (c : Config n) : BitString :=
  (List.range (TableauHistory.rowWidth n width)).map (TableauRow.encode width c)

theorem values_length (width : Nat) (c : Config n) : (values width c).length = TableauHistory.rowWidth n width := by
  simp [values]

theorem pin_source (base width : Nat) (c : Config n) (rest : LocalConstraints.System) :
    bits base (values width c) ++ SystemWriter.source rest =
      SystemWriter.source (TableauHistory.pin base width c :: rest) := by
  rw [source_eq]
  simp only [values, BitLiteralStream.literals_range, TableauHistory.pin]

theorem finish_source (base states : Nat) (rest : LocalConstraints.System) :
    bits (base + states) [true] ++ SystemWriter.source rest =
      SystemWriter.source (TableauHistory.finish base states :: rest) := by
  rw [source_eq]
  rfl

theorem pin_run (base width : Nat) (c : Config n) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base (values width c) word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape (values width c) base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (TableauRow.endBase base n width) (word ++ bits base (values width c)) 0
          (BinarySpan.frame (values width c) left) []) := by
  have he : base + (values width c).length = TableauRow.endBase base n width := by
    rw [values_length]
    simp only [TableauHistory.rowWidth, TableauRow.endBase]
    omega
  simpa only [he] using run_blank_tail (values width c) base word left

end PNP.Intuitionistic.SATArithmetic.PinnedRowSource
