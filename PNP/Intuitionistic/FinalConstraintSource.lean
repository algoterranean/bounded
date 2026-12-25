import PNP.Intuitionistic.PinnedRowSource
import PNP.TM.FramedMultiply

/-! The final acceptance constraint from a unary index register. This direct
47-state writer needs no singleton bitmap; it preserves the index for reuse. -/

namespace PNP.Intuitionistic.SATArithmetic.FinalConstraintSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def tail : TM 42 := seq (LiteralWriter.machine true) PinnedRowSource.footer
def machine : TM 47 := seq (FramedOutput.bit false) tail
def bits (index : Nat) : BitString := PinnedRowSource.bits index [true]
def runtime (index written : Nat) : Nat := LiteralWriter.runtime index (written + 1) + 18 * index + 10 * written + 69

theorem source_eq (base states : Nat) (rest : LocalConstraints.System) :
    bits (base + states) ++ SystemWriter.source rest =
      SystemWriter.source (TableauHistory.finish base states :: rest) :=
  PinnedRowSource.finish_source base states rest

theorem bits_length (index : Nat) : (bits index).length = index + 8 := by
  simp only [bits, PinnedRowSource.bits, BitLiteralStream.bits, BitLiteralStream.literals,
    CNFEncoding.literals, List.append_nil, List.length_cons, List.length_append, List.length_nil,
    CNFEncoding.literal_length]

theorem run (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps machine ⟨.running machine.start, layout index word (index + 8 + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout index (word ++ bits index) (spare + 1) left right⟩ := by
  let tagged := word ++ [false]
  let written := tagged ++ CNFEncoding.literal ⟨index, true⟩
  obtain ⟨a, ha, ht⟩ := PinnedRowSource.footer_run index written (spare + 1) left right
  obtain ⟨b, hb, hu⟩ := LiteralWriter.run true index tagged (spare + 1 + 4) left right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs (LiteralWriter.machine true) PinnedRowSource.footer _ _ _ b a .accept hu ht
  have hh := bit_run false index word (index + 3 + (spare + 1 + 4)) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (FramedOutput.bit false) tail _ _ _ (2 * index + 2 * word.length + 5) c .accept hh hv
  refine ⟨k, ?_, ?_⟩
  · simp only [tagged, written, List.length_append, List.length_cons, List.length_nil,
      CNFEncoding.literal_length, Nat.zero_add] at ha hb
    simp only [runtime]
    omega
  · have hin : index + 3 + (spare + 1 + 4) + 1 = index + 8 + spare + 1 := by omega
    rw [hin] at hr
    simpa only [written, tagged, bits, PinnedRowSource.bits, BitLiteralStream.bits, BitLiteralStream.literals,
      CNFEncoding.literals, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hr

def polynomial : Polynomial := Polynomial.add (Polynomial.compose LiteralWriter.polynomial [1, 1]) [69, 18]

theorem runtime_le (index written n : Nat) (h : index + written ≤ n) :
    runtime index written ≤ polynomial.eval n := by
  have hl := LiteralWriter.runtime_le index (written + 1) (n + 1) (by omega)
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_compose]
  have he : Polynomial.eval [1, 1] n = n + 1 := by simp [Polynomial.eval, Nat.add_comm]
  rw [he]
  simp only [runtime, Polynomial.eval]
  omega

theorem run_blank_tail (index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, layout index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (layout index (word ++ bits index) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (layout_blank_tail _ _ (index + 8 + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

def indexedTail : TM 49 := seq RemoteUnaryAppend.inward machine
def indexed : TM 71 := seq FramedMultiply.machine indexedTail
def index (states width clock : Nat) : Nat := states + clock * TableauHistory.rowWidth states width
def indexedSpace (states width clock : Nat) : Nat := clock * TableauHistory.rowWidth states width + index states width clock + 8
def indexedRuntime (states width clock written : Nat) : Nat :=
  FramedMultiply.runtime clock (TableauHistory.rowWidth states width) states written +
    TableauHistory.rowWidth states width + 2 + runtime (index states width clock) written

theorem indexed_source (states width clock : Nat) (rest : LocalConstraints.System) :
    bits (index states width clock) ++ SystemWriter.source rest =
      SystemWriter.source (TableauHistory.finish (TableauHistory.base states width clock) states :: rest) := by
  simpa only [index, TableauHistory.base, Nat.add_comm] using
    source_eq (TableauHistory.base states width clock) states rest

theorem indexed_run (states width clock : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ indexedRuntime states width clock word.length ∧
      steps indexed ⟨.running indexed.start,
        RemoteAdd.inputTape clock (TableauHistory.rowWidth states width) states word
          (indexedSpace states width clock + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (index states width clock) (word ++ bits (index states width clock)) (spare + 1)
          (RemoteUnaryAppend.innerFrame (TableauHistory.rowWidth states width) (RemoteUnaryAppend.innerFrame clock left)) right⟩ := by
  let r := TableauHistory.rowWidth states width
  let finalIndex := index states width clock
  let frame := RemoteUnaryAppend.innerFrame clock left
  obtain ⟨a, ha, ht⟩ := run finalIndex word spare (RemoteUnaryAppend.innerFrame r frame) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs RemoteUnaryAppend.inward machine _ _ _ (r + 2) a .accept
    (RemoteUnaryAppend.inward_run r finalIndex word (finalIndex + 8 + spare + 1) frame right) ht
  obtain ⟨c, hc, hv⟩ := FramedMultiply.run clock r states word (finalIndex + 8 + spare) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FramedMultiply.machine indexedTail _ _ _ c b .accept hv hu
  refine ⟨k, by simp only [indexedRuntime, r, finalIndex] at *; omega, ?_⟩
  simpa only [indexedSpace, r, finalIndex, Nat.add_assoc] using hr

def dimensionPolynomial : Polynomial := [2, 6]
def indexPolynomial : Polynomial := [0, 3, 5]
def indexedPolynomial : Polynomial := Polynomial.add (Polynomial.compose FramedMultiply.polynomial dimensionPolynomial)
  (Polynomial.add (Polynomial.compose polynomial indexPolynomial) [4, 5])

theorem indexedRuntime_le (states width clock written n : Nat) (h : states + width + clock + written ≤ n) :
    indexedRuntime states width clock written ≤ indexedPolynomial.eval n := by
  have hd : dimensionPolynomial.eval n = 6 * n + 2 := by simp [dimensionPolynomial, Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  have hi : indexPolynomial.eval n = 5 * n * n + 3 * n := by
    simp [indexPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  have hr : TableauHistory.rowWidth states width ≤ 5 * n + 2 := by simp only [TableauHistory.rowWidth]; omega
  have hm := Nat.mul_le_mul (show clock ≤ n by omega) hr
  have he : n * (5 * n + 2) = 5 * n * n + 2 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hm
  have hmul := FramedMultiply.runtime_le clock (TableauHistory.rowWidth states width) states written
    (dimensionPolynomial.eval n) (by rw [hd]; simp only [TableauHistory.rowWidth]; omega)
  have hwrite := runtime_le (index states width clock) written (indexPolynomial.eval n)
    (by rw [hi]; simp only [index]; omega)
  simp only [indexedPolynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval, indexedRuntime]
  omega

theorem indexed_run_blank_tail (states width clock : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ indexedRuntime states width clock word.length ∧ ∃ actual,
      steps indexed ⟨.running indexed.start,
        RemoteAdd.inputTape clock (TableauHistory.rowWidth states width) states word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (index states width clock) (word ++ bits (index states width clock)) 0
          (RemoteUnaryAppend.innerFrame (TableauHistory.rowWidth states width) (RemoteUnaryAppend.innerFrame clock left)) []) := by
  obtain ⟨k, hk, ht⟩ := indexed_run states width clock word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv indexed
    (RemoteAdd.input_blank_tail _ _ _ _ (indexedSpace states width clock + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.FinalConstraintSource
