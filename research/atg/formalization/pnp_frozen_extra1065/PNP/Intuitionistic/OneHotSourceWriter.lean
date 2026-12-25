import PNP.Intuitionistic.OneHotFieldWriter
import PNP.Intuitionistic.SystemWriter
import PNP.TM.FramedZeroSwap

/-! Write one complete nonempty one-hot constraint in the internal system
source format, including its leading 0 and final 11. The 222-state machine
restores both count fields and the base, so it can be reused by the tableau
generator. The source format and the frozen SAT format remain distinct. -/

namespace PNP.Intuitionistic.SATArithmetic.OneHotSourceWriter

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

/-- Surround an actual output machine with two inward and two outward scans. -/
def through (M : TM n) : TM (2 + (2 + (n + (2 + 2)))) :=
  seq inward (seq inward (seq M (seq outward outward)))

theorem through_index_run (M : TM n) (before after base finalBase : Nat) (word output : BitString)
    (capacity finalCapacity : Nat) (left right : List Symbol) (k : Nat)
    (h : steps M ⟨.running M.start, layout base word capacity (innerFrame after (innerFrame before left)) right⟩ k =
      ⟨.halted .accept, layout finalBase output finalCapacity (innerFrame after (innerFrame before left)) right⟩) :
    ∃ j, j ≤ k + 2 * before + 2 * after + 8 ∧
      steps (through M) ⟨.running (through M).start, RemoteAdd.inputTape before after base word capacity left right⟩ j =
        ⟨.halted .accept, RemoteAdd.inputTape before after finalBase output finalCapacity left right⟩ := by
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs outward outward _ _ _ (after + 2) (before + 2) .accept
    (outward_run after finalBase output finalCapacity (innerFrame before left) right)
    (RemoteAdd.outward_run before after finalBase output finalCapacity left right)
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs M (seq outward outward) _ _ _ k a .accept h ht
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs inward (seq M (seq outward outward)) _ _ _ (after + 2) b .accept
    (inward_run after base word capacity (innerFrame before left) right) hu
  obtain ⟨j, hj, hr⟩ := seq_bounded_runs inward (seq inward (seq M (seq outward outward))) _ _ _ (before + 2) c .accept
    (RemoteAdd.inward_run before after base word capacity left right) hv
  exact ⟨j, by omega, hr⟩

theorem through_run (M : TM n) (before after base : Nat) (word output : BitString)
    (capacity finalCapacity : Nat) (left right : List Symbol) (k : Nat)
    (h : steps M ⟨.running M.start, layout base word capacity (innerFrame after (innerFrame before left)) right⟩ k =
      ⟨.halted .accept, layout base output finalCapacity (innerFrame after (innerFrame before left)) right⟩) :
    ∃ j, j ≤ k + 2 * before + 2 * after + 8 ∧
      steps (through M) ⟨.running (through M).start, RemoteAdd.inputTape before after base word capacity left right⟩ j =
        ⟨.halted .accept, RemoteAdd.inputTape before after base output finalCapacity left right⟩ :=
  through_index_run M before after base base word output capacity finalCapacity left right k h

def header : TM 13 := through (FramedOutput.bit false)
def footer : TM 18 := through (pair true true)
def finish : TM 23 := seq footer FramedZeroSwap.machine
def writeField : TM 209 := seq OneHotFieldWriter.machine finish
def machine : TM 222 := seq header writeField

def bits (count base : Nat) : BitString := false :: (OneHotFieldWriter.bits 0 count base ++ [true, true])
def space (count base : Nat) : Nat := OneHotFieldWriter.space 0 count base + 3
def runtime (count base written : Nat) : Nat :=
  OneHotFieldWriter.runtime 0 count base (written + 1) + 6 * count + 6 * base + 6 * written +
    4 * (OneHotFieldWriter.bits 0 count base).length + 40

theorem space_eq (count base : Nat) :
    space count base = (bits count base).length + OneHotFieldWriter.freed 0 count := by
  simp only [space, bits, OneHotFieldWriter.space_eq, List.length_cons, List.length_append, List.length_nil]
  omega

theorem bits_encode (count base : Nat) :
    bits count base = false :: (CNFEncoding.clauses (OneHot.field base (count + 1)) ++ [true, true]) := by
  rw [bits, OneHotFieldWriter.bits_field]

theorem source_cons (count base : Nat) (rest : LocalConstraints.System) :
    bits count base ++ SystemWriter.source rest = SystemWriter.source (OneHot.field base (count + 1) :: rest) := by
  simp [bits_encode, SystemWriter.source, List.append_assoc]

theorem run (count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape 0 count base word (space count base + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape 0 count base (word ++ bits count base)
          (spare + OneHotFieldWriter.freed 0 count + 1) left right⟩ := by
  let tagged := word ++ [false]
  let written := tagged ++ OneHotFieldWriter.bits 0 count base
  let cap := spare + OneHotFieldWriter.freed 0 count + 1
  obtain ⟨a, ha, ht⟩ := FramedZeroSwap.run count [] 0 left
    (RemoteAdd.suffix base (written ++ [true, true]) cap right)
  obtain ⟨b, hb, hu⟩ := pair_run true true base written cap (innerFrame 0 (innerFrame count left)) right
  obtain ⟨c, hc, hv⟩ := through_run (pair true true) count 0 base written (written ++ [true, true])
    (cap + 2) cap left right b hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs footer FramedZeroSwap.machine _ _ _ c a .accept hv ht
  obtain ⟨e, he, hx⟩ := OneHotFieldWriter.run 0 count base tagged (spare + 2) left right
  have hcap : spare + 2 + OneHotFieldWriter.freed 0 count + 1 = cap + 2 := by simp only [cap]; omega
  rw [hcap, Nat.zero_add] at hx
  obtain ⟨f, hf, hy⟩ := seq_bounded_runs OneHotFieldWriter.machine finish _ _ _ e d .accept hx hw
  obtain ⟨g, hg, hz⟩ := through_run (FramedOutput.bit false) 0 count base word tagged
    (OneHotFieldWriter.space 0 count base + (spare + 2) + 1 + 1)
    (OneHotFieldWriter.space 0 count base + (spare + 2) + 1) left right
    (2 * base + 2 * word.length + 5)
    (bit_run false base word (OneHotFieldWriter.space 0 count base + (spare + 2) + 1)
      (innerFrame count (innerFrame 0 left)) right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs header writeField _ _ _ g f .accept hz hy
  refine ⟨k, ?_, ?_⟩
  · simp only [tagged, written, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hb he hc
    simp only [runtime]
    omega
  · have hcInput : OneHotFieldWriter.space 0 count base + (spare + 2) + 1 + 1 = space count base + spare + 1 := by
      simp only [space]
      omega
    rw [hcInput] at hr
    simpa only [tagged, written, cap, bits, RemoteAdd.inputTape, List.append_assoc, List.cons_append, List.nil_append]
      using hr

def polynomial : Polynomial := Polynomial.add (Polynomial.compose OneHotFieldWriter.polynomial [1, 1])
  (Polynomial.add (Polynomial.scalarMul 4 OneHotFieldWriter.sizePolynomial) [40, 6])

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = OneHotFieldWriter.polynomial.eval (n + 1) +
      4 * OneHotFieldWriter.sizePolynomial.eval n + 6 * n + 40 := by
  simp [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval_scalarMul,
    Polynomial.eval, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem runtime_le (count base written n : Nat) (h : base + count + written + 1 ≤ n) :
    runtime count base written ≤ polynomial.eval n := by
  have hp := OneHotFieldWriter.runtime_le 0 count base (written + 1) (n + 1) (by omega)
  have hm := OneHotFieldWriter.measure_le 0 count base written n (by omega)
  have hl : (OneHotFieldWriter.bits 0 count base).length ≤ OneHotFieldWriter.sizePolynomial.eval n := by
    simp only [OneHotFieldWriter.measure] at hm
    omega
  rw [polynomial_eval, runtime]
  omega

theorem bits_length_le (count base n : Nat) (h : base + count + 1 ≤ n) :
    (bits count base).length ≤ OneHotFieldWriter.sizePolynomial.eval n + 3 := by
  have hm := OneHotFieldWriter.measure_le 0 count base 0 n (by omega)
  simp only [OneHotFieldWriter.measure] at hm
  simp only [bits, List.length_cons, List.length_append, List.length_nil]
  omega

theorem run_blank_tail (count base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape 0 count base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape 0 count base (word ++ bits count base) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space count base + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.OneHotSourceWriter
