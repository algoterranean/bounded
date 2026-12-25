import PNP.TM.UnaryAppend
import PNP.Intuitionistic.CNFEncoding
import PNP.Complexity.Polynomial

/-!
# A physical writer for the frozen SAT literal encoding

For each of the two fixed signs this is a 22-state machine. The index lives in
a unary tape register and is preserved. Starting and ending at the left
register mark, it appends exactly `CNFEncoding.literal` to the existing output.
The capacity and both exterior frames have explicit contracts. This is a
prepared-workspace subroutine, not yet the total bounded-SAT transducer.
-/

namespace PNP.Intuitionistic.SATArithmetic.LiteralWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.Complexity

def machine (positive : Bool) : TM 22 :=
  seq (pair (!positive) positive) (seq UnaryAppend.machine (FramedOutput.bit false))

def runtime (index written : Nat) : Nat :=
  index * (2 * (index + written) + 16) + 6 * written + 24

/-- The register and old output are untouched, and precisely `index + 3`
    blanks are consumed. The two signs have the same time bound. -/
theorem run (positive : Bool) (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps (machine positive)
        ⟨.running (machine positive).start,
          layout index word (index + 3 + spare) leftFrame rightFrame⟩ k =
        ⟨.halted .accept,
          layout index (word ++ CNFEncoding.literal ⟨index, positive⟩) spare leftFrame rightFrame⟩ := by
  let tagged := word ++ [!positive, positive]
  obtain ⟨kt, hkt, ht⟩ := pair_run (!positive) positive index word (index + (spare + 1)) leftFrame rightFrame
  obtain ⟨ku, hku, hu⟩ := seq_bounded_runs UnaryAppend.machine (FramedOutput.bit false) _ _ _ _ _ .accept
    (UnaryAppend.run index tagged (spare + 1) leftFrame rightFrame)
    (bit_run false index (tagged ++ List.replicate index true) spare leftFrame rightFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (pair (!positive) positive)
    (seq UnaryAppend.machine (FramedOutput.bit false)) _ _ _ kt ku .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · have htime : (4 * index + 4 * word.length + 12) +
        ((index * (2 * (index + tagged.length) + 4) + 3) +
          (2 * index + 2 * (tagged ++ List.replicate index true).length + 5)) =
        runtime index word.length := by
      simp only [tagged, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate, runtime]
      simp only [Nat.mul_add]
      omega
    omega
  · have hcapacity : index + (spare + 1) + 2 = index + 3 + spare := by omega
    rw [hcapacity] at hr
    have hout : (tagged ++ List.replicate index true) ++ [false] =
        word ++ CNFEncoding.literal ⟨index, positive⟩ := by
      cases positive <;> simp [tagged, CNFEncoding.literal, VerifierToken.tag,
        PrefixCode.encodeNat, List.append_assoc]
    rw [hout] at hr
    exact hr

/-- A uniform quadratic in the total register/output length. This bounds the
    actual execution above, rather than merely the length of its result. -/
def polynomial : Polynomial := [24, 16, 2]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 2 * n * n + 16 * n + 24 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm]

theorem runtime_le (index written n : Nat) (h : index + written ≤ n) :
    runtime index written ≤ polynomial.eval n := by
  have hi : index ≤ n := by omega
  have hp := Nat.mul_le_mul hi h
  have hr : runtime index written = 2 * (index * (index + written)) +
      16 * index + 6 * written + 24 := by
    simp only [runtime, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm]
  rw [hr, polynomial_eval]
  have hn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
  rw [hn]
  omega

theorem polynomial_run (positive : Bool) (index n : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) (h : index + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧
      steps (machine positive)
        ⟨.running (machine positive).start,
          layout index word (index + 3 + spare) leftFrame rightFrame⟩ k =
        ⟨.halted .accept,
          layout index (word ++ CNFEncoding.literal ⟨index, positive⟩) spare leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, hr⟩ := run positive index word spare leftFrame rightFrame
  exact ⟨k, Nat.le_trans hk (runtime_le index word.length n h), hr⟩

end PNP.Intuitionistic.SATArithmetic.LiteralWriter
