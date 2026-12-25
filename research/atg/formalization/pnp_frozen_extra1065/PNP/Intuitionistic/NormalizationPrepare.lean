import PNP.Intuitionistic.NormalizationRegisters
import PNP.Intuitionistic.SystemCount

/-! Write normalization through a preserved binary source and restore its
entry cursor. The two retained arithmetic fields become binary padding beyond
the original source. The 144-state machine leaves an empty count register and
the original selector base, ready for the whole-system writer. -/

namespace PNP.Intuitionistic.SATArithmetic.NormalizationPrepare

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.TM.Tape PNP.Complexity

def padding (count total : Nat) : BitString := false :: (List.replicate count true ++ false :: List.replicate total true)

def merge : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .zero, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.running 2, .zero, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem merge_run (source : BitString) (count total base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps merge ⟨.running merge.start, RemoteAdd.inputTape total 0 base word capacity
      (innerFrame count (BinarySpan.frame source left)) right⟩ (source.length + count + 3) =
      ⟨.halted .accept, StreamGuard.cursor (source ++ padding count total) 0 base word capacity (.mark :: left) right⟩ := by
  let rest := RemoteAdd.suffix total [] 0 (StreamGuard.registers 0 base word capacity right)
  have h0 := step_left merge 0 .mark .zero (.running 1) (innerFrame count (BinarySpan.frame source left)) rest rfl
  have h1 := scan_left merge 1 id (List.replicate count .one) (.mark :: BinarySpan.frame source left) (.zero :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_fromLeft merge 1 .mark .zero (.running 2) (BinarySpan.frame source left) (List.replicate count .one ++ .zero :: rest) rfl
  have h3 := scan_bits_left merge 2 source (.mark :: left) (.zero :: (List.replicate count .one ++ .zero :: rest))
    (by intro b; cases b <;> rfl)
  have h4 : steps merge ⟨.running 2,
      fromLeft (.mark :: left) (source.map bitToSymbol ++ .zero :: (List.replicate count .one ++ .zero :: rest))⟩ 1 =
      ⟨.halted .accept, fromRight (.mark :: left) (source.map bitToSymbol ++ .zero :: (List.replicate count .one ++ .zero :: rest))⟩ := rfl
  have ht := chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) h4
  have he : 1 + count + 1 + source.length + 1 = source.length + count + 3 := by omega
  rw [he] at ht
  simpa [rest, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape, innerFrame,
    BinarySpan.frame, StreamGuard.cursor, StreamGuard.registers, padding, List.map_append,
    List.map_replicate, List.append_assoc, bitToSymbol] using ht

def tail : TM 142 := seq NormalizationRegisters.machine merge
def machine : TM 144 := seq BinarySpan.inward tail

def runtime (sourceLength count base written : Nat) : Nat :=
  NormalizationRegisters.runtime count base written + 2 * sourceLength + count + 5

theorem run (source : BitString) (count base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime source.length count base word.length ∧
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape source count base word
        (count + NormalizationWriter.space 0 (base + count) + spare + 3) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor (source ++ padding count (base + count)) 0 base
          (word ++ NormalizationWriter.prefixBits 0 (base + count)) (spare + count + 1) (.mark :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := NormalizationRegisters.run count base word spare (BinarySpan.frame source left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs NormalizationRegisters.machine merge _ _ _ a (source.length + count + 3) .accept ht
    (merge_run source count (base + count) base (word ++ NormalizationWriter.prefixBits 0 (base + count))
      (spare + count + 1) left right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward tail _ _ _ (source.length + 2) b .accept
    (BinarySpan.inward_run source (RemoteAdd.suffix count [] 0 (RemoteAdd.suffix base word
      (count + NormalizationWriter.space 0 (base + count) + spare + 3) right)) left) hu
  exact ⟨k, by simp only [runtime]; omega, hr⟩

def polynomial : Polynomial := Polynomial.add NormalizationRegisters.polynomial [5, 3]

theorem runtime_le (sourceLength count base written n : Nat) (h : sourceLength + count + base + written ≤ n) :
    runtime sourceLength count base written ≤ polynomial.eval n := by
  have hr := NormalizationRegisters.runtime_le count base written n (by omega)
  have hp : Polynomial.eval [5, 3] n = 3 * n + 5 := by simp [Polynomial.eval, Nat.mul_comm, Nat.add_comm]
  rw [runtime, polynomial, Polynomial.eval_add, hp]
  omega

theorem run_blank_tail (source : BitString) (count base n : Nat) (word : BitString) (left : List Symbol)
    (h : source.length + count + base + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, ConstraintWriter.inputTape source count base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (StreamGuard.cursor (source ++ padding count (base + count)) 0 base
          (word ++ NormalizationWriter.prefixBits 0 (base + count)) 0 (.mark :: left) []) := by
  obtain ⟨k, hk, ht⟩ := run source count base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (ConstraintWriter.input_blank_tail _ _ _ _ (count + NormalizationWriter.space 0 (base + count) + 0 + 3) left).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le source.length count base word.length n h), actual, ha,
    he.trans (StreamGuard.cursor_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.NormalizationPrepare
