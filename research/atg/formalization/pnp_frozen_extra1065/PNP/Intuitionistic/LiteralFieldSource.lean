import PNP.TM.UnaryFieldOutput
import PNP.Intuitionistic.LiteralWriter

/-! Emit a signed literal from the first unary field, crossing a fixed number
of remaining fields. The first field is preserved in the left frame, and the
machine stops at the next field's anchor. -/
namespace PNP.Intuitionistic.SATArithmetic.LiteralFieldSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity
open UnaryFieldOutput

def size (depth : Nat) : Nat := UnaryFieldOutput.size 10 (depth+1)+
  ((UnaryFieldOutput.size 5 depth+5)+UnaryFieldOutput.size 5 depth)
def machine (depth : Nat) (positive : Bool) : TM (size depth) :=
  seq (through (pair (!positive) positive) (depth+1)) (seq (repeatBits depth true) (across depth false))

def runtime (fields : List Nat) (count base written : Nat) : Nat :=
  count*(2*fields.sum+4*fields.length+2*base+2*written+4*count+13)+
    4*count+4*fields.sum+8*fields.length+6*base+6*written+27

theorem run (fields : List Nat) (positive : Bool) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime fields count base word.length ∧
      steps (machine fields.length positive) ⟨.running (machine fields.length positive).start,
        tape (count :: fields) base word (count+3+spare) left right⟩ k =
        ⟨.halted .accept, tape fields base (word ++ CNFEncoding.literal ⟨count,positive⟩) spare
          (innerFrame count left) right⟩ := by
  let tagged := word ++ [!positive,positive]
  let copied := tagged ++ List.replicate count true
  obtain ⟨a, ha, ht⟩ := across_run fields false base copied spare (innerFrame count left) right
  obtain ⟨b, hb, hu⟩ := repeat_run fields true count base tagged (spare+1) left right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs (repeatBits fields.length true) (across fields.length false) _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hw⟩ := pair_run (!positive) positive base word (count+(spare+1)) (frame (count :: fields) left) right
  obtain ⟨e, he, hx⟩ := through_run (pair (!positive) positive) (count :: fields) base word tagged
    (count+(spare+1)+2) (count+(spare+1)) left right d hw
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (through (pair (!positive) positive) (fields.length+1))
    (seq (repeatBits fields.length true) (across fields.length false)) _ _ _ e c .accept hx hv
  refine ⟨k, ?_, ?_⟩
  · simp only [tagged, copied, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      List.sum_cons, repeatRuntime, Nat.zero_add] at ha hb he
    have hm : count*(2*fields.sum+4*fields.length+2*base+2*(word.length+2)+4*count+9) =
        count*(2*fields.sum+4*fields.length+2*base+2*word.length+4*count+13) := by congr 1; omega
    rw [hm] at hb
    simp only [runtime]
    omega
  · have hc : count+(spare+1)+2 = count+3+spare := by omega
    have hout : copied ++ [false] = word ++ CNFEncoding.literal ⟨count,positive⟩ := by
      cases positive <;> simp [copied, tagged, CNFEncoding.literal, VerifierToken.tag,
        PrefixCode.encodeNat, List.append_assoc]
    simpa only [hc, hout] using hr

def polynomial : Polynomial := [27,21,4]

theorem runtime_le (fields : List Nat) (count base written n : Nat)
    (h : count+fields.sum+fields.length+base+written ≤ n) : runtime fields count base written ≤ polynomial.eval n := by
  have hm := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2*fields.sum+4*fields.length+2*base+2*written+4*count+13 ≤ 4*n+13 by omega)
  have he : n*(4*n+13) = 4*n*n+13*n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hm
  have hp : polynomial.eval n = 4*n*n+21*n+27 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [runtime, hp]
  omega

theorem run_blank_tail (fields : List Nat) (positive : Bool) (count base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime fields count base word.length ∧ ∃ actual,
      steps (machine fields.length positive) ⟨.running (machine fields.length positive).start,
        tape (count :: fields) base word 0 left []⟩ k = ⟨.halted .accept, actual⟩ ∧
        TapeEquiv actual (tape fields base (word ++ CNFEncoding.literal ⟨count,positive⟩) 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run fields positive count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine fields.length positive)
    (tape_blank_tail (count :: fields) base word (count+3+0) left).symm ht
  exact ⟨k, hk, actual, ha, he⟩

end PNP.Intuitionistic.SATArithmetic.LiteralFieldSource
