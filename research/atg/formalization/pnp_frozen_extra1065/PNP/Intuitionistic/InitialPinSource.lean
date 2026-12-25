import PNP.Intuitionistic.InitialRowBitmap
import PNP.TM.BinarySourceSetup

/-! Generate the first constraint's source from binary input and prepared
numeric fields. One fixed 417-state machine generates the canonical initial
row, physically closes its bitmap, and writes the exact initial pin. -/
namespace PNP.Intuitionistic.SATArithmetic.InitialPinSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.Complexity PNP.Problems

abbrev values (M : EffNTM n) (input : BitString) (clock : Nat) : BitString :=
  PinnedRowSource.values (WindowHistory.width input clock) (WindowHistory.initial M input clock)

def fields (M : EffNTM n) (input : BitString) (clock : Nat) : List Nat :=
  [M.start.val, n+1-M.start.val, clock+2, input.length+clock+1, clock+1]

def inputTape (M : EffNTM n) (input : BitString) (clock capacity : Nat) (left right : List Symbol) : Tape :=
  BitmapPrefix.tape (fields M input clock) input 0 [] capacity left right

def bitmapFrame (M : EffNTM n) (input : BitString) (clock : Nat) (left : List Symbol) : List Symbol :=
  InitialRowBitmap.frame M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input left

def frame (M : EffNTM n) (input : BitString) (clock : Nat) (left : List Symbol) : List Symbol :=
  BinarySpan.frame (values M input clock) (.mark :: bitmapFrame M input clock left)

def bits (M : EffNTM n) (input : BitString) (clock : Nat) : BitString :=
  PinnedRowSource.bits 0 (values M input clock)

def space (M : EffNTM n) (input : BitString) (clock : Nat) : Nat :=
  (values M input clock).length + PinnedRowSource.space 0 (values M input clock) + 2

def runtime (M : EffNTM n) (input : BitString) (clock : Nat) : Nat :=
  InitialRowBitmap.runtime M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input.length 0 0 +
    2 * (values M input clock).length + 6 + PinnedRowSource.runtime 0 (values M input clock) 0

def writePin : TM 113 := seq BinarySourceSetup.fromZero PinnedRowSource.machine
def machine : TM 417 := seq InitialRowBitmap.machine writePin

theorem source_eq (M : EffNTM n) (input : BitString) (clock : Nat) (rest : LocalConstraints.System) :
    bits M input clock ++ SystemWriter.source rest =
      SystemWriter.source (TableauHistory.pin 0 (WindowHistory.width input clock) (WindowHistory.initial M input clock) :: rest) :=
  PinnedRowSource.pin_source 0 _ _ rest

theorem run (M : EffNTM n) (input : BitString) (clock spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime M input clock ∧
      steps machine ⟨.running machine.start, inputTape M input clock (space M input clock + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (TableauHistory.rowWidth n (WindowHistory.width input clock))
          (bits M input clock) (spare + 1) (frame M input clock left) right⟩ := by
  let v := values M input clock
  let gf := bitmapFrame M input clock left
  let cap := PinnedRowSource.space 0 v + spare + 1
  obtain ⟨a, ha, ht⟩ := PinnedRowSource.run v 0 [] spare (.mark :: gf) right
  obtain ⟨b, hb, hu⟩ := BinarySourceSetup.fromZero_run v cap gf right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs BinarySourceSetup.fromZero PinnedRowSource.machine _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := InitialRowBitmap.run M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1)
    input 0 [] (cap+2) left right
  rw [InitialRowBitmap.bits_initial] at hw
  simp only [List.nil_append] at hw
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs InitialRowBitmap.machine writePin _ _ _ d c .accept hw hv
  refine ⟨k, ?_, ?_⟩
  · simp only [v, List.length_nil] at ha hb hd
    simp only [runtime]
    omega
  · have hcap : TableauHistory.rowWidth n (WindowHistory.width input clock) + (cap+2) = space M input clock + spare + 1 := by
      simp only [space, cap, v, values, PinnedRowSource.values_length]; omega
    simpa only [inputTape, fields, hcap, v, gf, frame, bits, Nat.zero_add, List.nil_append,
      PinnedRowSource.values_length] using hr

def dimensionPolynomial : Polynomial := [22,10]
def polynomial : Polynomial := Polynomial.add InitialRowBitmap.initialPolynomial
  (Polynomial.add (Polynomial.compose PinnedRowSource.polynomial dimensionPolynomial) [50,20])
def sizePolynomial : Polynomial := Polynomial.compose [7,5,1] dimensionPolynomial

theorem values_length_le (M : EffNTM n) (input : BitString) (clock N : Nat) (h : n+clock+input.length ≤ N) :
    (values M input clock).length ≤ dimensionPolynomial.eval N := by
  simp only [values, PinnedRowSource.values_length, TableauHistory.rowWidth, WindowHistory.width,
    dimensionPolynomial, Polynomial.eval]
  omega

theorem runtime_le (M : EffNTM n) (input : BitString) (clock N : Nat) (h : n+clock+input.length ≤ N) :
    runtime M input clock ≤ polynomial.eval N := by
  have hg := InitialRowBitmap.initialRuntime_le M input.length clock 0 0
  simp only [Nat.add_zero] at hg
  have hm := Polynomial.eval_mono InitialRowBitmap.initialPolynomial h
  have hl := values_length_le M input clock N h
  have hp := PinnedRowSource.runtime_le (values M input clock) 0 0 (dimensionPolynomial.eval N) (by omega)
  have he : dimensionPolynomial.eval N = 10*N+22 := by simp [dimensionPolynomial, Polynomial.eval, Nat.add_comm, Nat.mul_comm]
  rw [he] at hl
  simp only [polynomial, Polynomial.eval_add, Polynomial.eval_compose, runtime, Polynomial.eval]
  omega

theorem space_le (M : EffNTM n) (input : BitString) (clock N : Nat) (h : n+clock+input.length ≤ N) :
    space M input clock ≤ sizePolynomial.eval N := by
  let bound := dimensionPolynomial.eval N
  have hl : (values M input clock).length ≤ bound := values_length_le M input clock N h
  have hb := BitLiteralStream.bits_length_le (values M input clock) 0
  simp only [Nat.zero_add] at hb
  have hm := Nat.mul_le_mul hl (show (values M input clock).length+3 ≤ bound+3 by omega)
  have he : Polynomial.eval [7,5,1] bound = bound*bound+5*bound+7 := by
    simp [Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [sizePolynomial, Polynomial.eval_compose]
  change space M input clock ≤ Polynomial.eval [7,5,1] bound
  rw [he]
  simp only [Nat.mul_add, Nat.mul_comm] at hb hm
  simp only [space, PinnedRowSource.space, BitLiteralStream.space]
  omega

theorem space_eq (M : EffNTM n) (input : BitString) (clock : Nat) :
    space M input clock = (bits M input clock).length + 2 * (values M input clock).length + 2 := by
  simp only [space, bits, PinnedRowSource.space, PinnedRowSource.bits, BitLiteralStream.space,
    List.length_cons, List.length_append, List.length_nil]
  omega

theorem bits_length_le (M : EffNTM n) (input : BitString) (clock N : Nat) (h : n+clock+input.length ≤ N) :
    (bits M input clock).length ≤ sizePolynomial.eval N := by
  have hs := space_le M input clock N h
  rw [space_eq] at hs
  omega

theorem frame_length (M : EffNTM n) (input : BitString) (clock : Nat) (left : List Symbol) :
    (frame M input clock left).length = left.length + 2*n + 7*input.length + 13*clock + 35 := by
  have hs := M.start.isLt
  simp only [frame, bitmapFrame, InitialRowBitmap.frame, BinarySpan.frame, RemoteUnaryAppend.innerFrame,
    List.length_append, List.length_reverse, List.length_map, List.length_cons, List.length_replicate,
    values, PinnedRowSource.values_length, TableauHistory.rowWidth, WindowHistory.width]
  omega

theorem frame_length_le (M : EffNTM n) (input : BitString) (clock N : Nat) (left : List Symbol)
    (h : n+clock+input.length ≤ N) :
    (frame M input clock left).length ≤ left.length + 13*N + 35 := by
  rw [frame_length]
  omega

theorem run_blank_tail (M : EffNTM n) (input : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k ≤ runtime M input clock ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape M input clock 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (TableauHistory.rowWidth n (WindowHistory.width input clock))
          (bits M input clock) 0 (frame M input clock left) []) := by
  obtain ⟨k, hk, ht⟩ := run M input clock 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (BitmapPrefix.tape_blank_tail (fields M input clock) input 0 [] (space M input clock+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

theorem polynomial_run (M : EffNTM n) (input : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k ≤ polynomial.eval (n+clock+input.length) ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape M input clock 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (TableauHistory.rowWidth n (WindowHistory.width input clock))
          (bits M input clock) 0 (frame M input clock left) []) := by
  obtain ⟨k, hk, actual, ha, he⟩ := run_blank_tail M input clock left
  exact ⟨k, Nat.le_trans hk (runtime_le M input clock _ (Nat.le_refl _)), actual, ha, he⟩

end PNP.Intuitionistic.SATArithmetic.InitialPinSource
