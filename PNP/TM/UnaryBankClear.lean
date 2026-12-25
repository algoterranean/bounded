import PNP.TM.UnaryFieldOutput
import PNP.TM.FramedUnseed
import PNP.TM.FramedReset

/-! Clear a fixed bank of temporary unary registers. Reset the innermost
register, remove its empty delimiter, and work outward until only a zero
accumulator remains. Every removed symbol becomes trailing blank capacity;
the binary output and both exterior frames remain exact. -/
namespace PNP.TM.UnaryBankClear

open PNP.Strings PNP.Complexity Tape FramedOutput UnaryFieldOutput

def size : Nat → Nat
  | 0 => 14
  | depth+1 => UnaryFieldOutput.size (size depth) 1+(13+14)

def finish : TM 27 := seq FramedUnseed.machine FramedReset.machine
def machine : (depth : Nat) → TM (size depth)
  | 0 => FramedReset.machine
  | depth+1 => seq (through (machine depth) 1) finish

def freed (fields : List Nat) (base : Nat) := fields.sum+fields.length+base
def localRuntime (count written : Nat) := 2*count+4+FramedUnseed.runtime count written+FramedReset.runtime count written
def runtime : List Nat → Nat → Nat → Nat
  | [], base, written => FramedReset.runtime base written
  | count :: fields, base, written => runtime fields base written+localRuntime count written

theorem run (fields : List Nat) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime fields base word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape fields base word (spare+1) left right⟩ k =
        ⟨.halted .accept,layout 0 word (spare+freed fields base+1) left right⟩ := by
  induction fields generalizing left with
  | nil =>
      simpa only [freed, List.sum_nil, List.length_nil, Nat.zero_add] using FramedReset.run base word spare left right
  | cons count fields ih =>
      obtain ⟨a, ha, ht⟩ := ih (RemoteUnaryAppend.innerFrame count left)
      obtain ⟨b, hb, hu⟩ := through_transform_run (machine fields.length) [count] fields [] base 0 word word
        (spare+1) (spare+freed fields base+1) left right a ht
      obtain ⟨c, hc, hv⟩ := FramedUnseed.run count word (spare+freed fields base) left right
      obtain ⟨d, hd, hw⟩ := FramedReset.run count word (spare+freed fields base+1) left right
      obtain ⟨e, he, hx⟩ := seq_bounded_runs FramedUnseed.machine FramedReset.machine _ _ _ c d .accept hv (by
        simpa only [Nat.add_assoc] using hw)
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs (through (machine fields.length) 1) finish _ _ _ b e .accept hu hx
      refine ⟨k, ?_, ?_⟩
      · simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hb
        simp only [runtime, localRuntime]
        omega
      · have hcap : spare+(freed fields base+(1+(count+1))) = spare+freed (count :: fields) base+1 := by
          simp only [freed, List.sum_cons, List.length_cons]
          omega
        simpa only [hcap] using hr

def bodyPolynomial : Polynomial := Polynomial.add FramedReset.polynomial [11,6]
def polynomial (depth : Nat) := Polynomial.scalarMul (depth+1) bodyPolynomial

theorem localRuntime_le (count written n : Nat) (h : count+written ≤ n) :
    localRuntime count written ≤ bodyPolynomial.eval n := by
  have ht := FramedReset.runtime_le count written n h
  simp only [localRuntime, FramedUnseed.runtime, bodyPolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem runtime_le (fields : List Nat) (base written n : Nat) (h : fields.sum+fields.length+base+written ≤ n) :
    runtime fields base written ≤ (polynomial fields.length).eval n := by
  induction fields with
  | nil =>
      have ht := FramedReset.runtime_le base written n (by simpa only [List.sum_nil, List.length_nil, Nat.zero_add] using h)
      simp only [runtime, polynomial, List.length_nil, Nat.zero_add, Polynomial.eval_scalarMul, Nat.one_mul,
        bodyPolynomial, Polynomial.eval_add]
      omega
  | cons count fields ih =>
      have hn : fields.sum+fields.length+base+written ≤ n := by
        simp only [List.sum_cons, List.length_cons] at h
        omega
      have ht := ih hn
      have hc := localRuntime_le count written n (by simp only [List.sum_cons, List.length_cons] at h; omega)
      simp only [runtime, polynomial, Polynomial.eval_scalarMul, List.length_cons] at *
      have he : (fields.length+1+1)*bodyPolynomial.eval n = (fields.length+1)*bodyPolynomial.eval n+bodyPolynomial.eval n := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [he]
      exact Nat.add_le_add ht hc

theorem run_blank_tail (fields : List Nat) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime fields base word.length ∧ ∃ actual,
      steps (machine fields.length) ⟨.running (machine fields.length).start,tape fields base word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (layout 0 word 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run fields base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine fields.length) (tape_blank_tail fields base word 1 left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (layout_blank_tail 0 word (0+freed fields base+1) left)⟩

end PNP.TM.UnaryBankClear
