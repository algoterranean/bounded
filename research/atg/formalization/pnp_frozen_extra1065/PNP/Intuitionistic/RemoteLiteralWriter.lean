import PNP.Intuitionistic.LiteralWriter
import PNP.TM.RemoteUnaryAppend
import PNP.TM.FramedOutputEquiv

/-! Write a frozen literal from an outer unary index while retaining a second
index next to the output. The 29-state machine returns at the inner anchor,
ready to write a literal from that other index. -/

namespace PNP.Intuitionistic.SATArithmetic.RemoteLiteralWriter

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.TM.Tape

def header (positive : Bool) : TM 14 := seq (seq inward (pair (!positive) positive)) outward
def machine (positive : Bool) : TM 29 := seq (header positive)
  (seq RemoteUnaryAppend.machine (FramedOutput.bit false))

theorem header_run (positive : Bool) (count index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * count + 4 * index + 4 * word.length + 16 ∧
      steps (header positive)
        ⟨.running (header positive).start, FramedFor.inputTape count index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape count index (word ++ [!positive, positive]) spare leftFrame rightFrame⟩ := by
  obtain ⟨j, hj, ht⟩ := pair_run (!positive) positive index word spare (innerFrame count leftFrame) rightFrame
  obtain ⟨i, hi, hu⟩ := seq_bounded_runs inward (pair (!positive) positive) _ _ _ (count + 2) j .accept
    (inward_run count index word (spare + 2) leftFrame rightFrame) ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (seq inward (pair (!positive) positive)) outward _ _ _ i (count + 2) .accept
    hu (outward_run count index (word ++ [!positive, positive]) spare leftFrame rightFrame)
  exact ⟨k, by omega, hr⟩

def runtime (count index written : Nat) : Nat :=
  count * (2 * index + 2 * written + 4 * count + 13) + 4 * count + 6 * index + 6 * written + 27

theorem run (positive : Bool) (count index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧
      steps (machine positive)
        ⟨.running (machine positive).start, FramedFor.inputTape count index word
          (count + 3 + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout index (word ++ CNFEncoding.literal ⟨count, positive⟩) (spare + 1)
          (innerFrame count leftFrame) rightFrame⟩ := by
  let tagged := word ++ [!positive, positive]
  obtain ⟨i, hi, ht⟩ := header_run positive count index word (count + spare + 2) leftFrame rightFrame
  obtain ⟨j, hj, hu⟩ := RemoteUnaryAppend.run count index tagged (spare + 1) leftFrame rightFrame
  obtain ⟨a, ha, hv⟩ := seq_bounded_runs RemoteUnaryAppend.machine (FramedOutput.bit false) _ _ _
    j (2 * index + 2 * (tagged ++ List.replicate count true).length + 5) .accept hu
    (bit_run false index (tagged ++ List.replicate count true) (spare + 1) (innerFrame count leftFrame) rightFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (header positive)
    (seq RemoteUnaryAppend.machine (FramedOutput.bit false)) _ _ _ i a .accept ht hv
  refine ⟨k, ?_, ?_⟩
  · have htime : (2 * count + 4 * index + 4 * word.length + 16) +
        (count * (2 * index + 2 * tagged.length + 4 * count + 9) + 2) +
        (2 * index + 2 * (tagged ++ List.replicate count true).length + 5) =
        runtime count index word.length := by
      simp only [tagged, runtime, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate, Nat.mul_add]
      omega
    omega
  · have hc : count + spare + 2 + 2 = count + 3 + spare + 1 := by omega
    rw [hc] at hr
    have hout : (tagged ++ List.replicate count true) ++ [false] =
        word ++ CNFEncoding.literal ⟨count, positive⟩ := by
      cases positive <;> simp [tagged, CNFEncoding.literal, VerifierToken.tag,
        PrefixCode.encodeNat, List.append_assoc]
    rwa [hout] at hr

def polynomial : Polynomial := [27, 19, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 19 * n + 27 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm]

theorem runtime_le (count index written n : Nat) (h : count + index + written ≤ n) :
    runtime count index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * index + 2 * written + 4 * count + 13 ≤ 4 * n + 13 by omega)
  have he : n * (4 * n + 13) = 4 * n * n + 13 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (positive : Bool) (count index : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧ ∃ actual,
      steps (machine positive)
        ⟨.running (machine positive).start, FramedFor.inputTape count index word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (layout index (word ++ CNFEncoding.literal ⟨count, positive⟩) 0 (innerFrame count leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run positive count index word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine positive)
    (FramedFor.input_blank_tail count index word (count + 3 + 0 + 1) leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.RemoteLiteralWriter
