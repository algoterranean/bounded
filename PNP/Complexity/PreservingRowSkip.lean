import PNP.TM.PreservingListSkip
import PNP.TM.Repeat
import PNP.Complexity.TransitionRow

/-! Traverse a complete canonical row while restoring every master bit.
The finite repetition count is four; list lengths remain tape data. -/

namespace PNP.Complexity.PreservingRowSkip

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP SegmentScan

theorem list_encoding (values : List (Transition n)) :
    PrefixCode.nat.list.encode (values.map encodeTransition) = (transitionCode n).list.encode values := by
  have hi : PrefixCode.encodeItems PrefixCode.nat (values.map encodeTransition) =
      PrefixCode.encodeItems (transitionCode n) values := by
    induction values with
    | nil => rfl
    | cons value values ih =>
      change PrefixCode.encodeNat (encodeTransition value) ++ PrefixCode.encodeItems PrefixCode.nat (values.map encodeTransition) =
        PrefixCode.encodeNat (encodeTransition value) ++ PrefixCode.encodeItems (transitionCode n) values
      rw [ih]
  simp only [PrefixCode.list, List.length_map, hi]

theorem list_run (values : List (Transition n)) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * ((transitionCode n).list.encode values).length * ((transitionCode n).list.encode values).length ∧
      steps PreservingListSkip.machine ⟨.running PreservingListSkip.machine.start,
        fromRight older (((transitionCode n).list.encode values).map bitToSymbol ++ rest)⟩ k =
        ⟨.halted .accept, fromRight ((((transitionCode n).list.encode values).map bitToSymbol).reverse ++ older) rest⟩ := by
  simpa only [list_encoding] using PreservingListSkip.run (values.map encodeTransition) older rest

theorem lists_run (lists : List (List (Transition n))) (older rest : List Symbol) (cap : Nat)
    (hs : (PrefixCode.encodeItems (transitionCode n).list lists).length ≤ cap) :
    ∃ k, k ≤ 2 * lists.length * cap * cap + 1 ∧
      steps (Repeat.machine PreservingListSkip.machine lists.length)
        ⟨.running (Repeat.machine PreservingListSkip.machine lists.length).start,
          fromRight older ((PrefixCode.encodeItems (transitionCode n).list lists).map bitToSymbol ++ rest)⟩ k =
        ⟨.halted .accept, fromRight
          (((PrefixCode.encodeItems (transitionCode n).list lists).map bitToSymbol).reverse ++ older) rest⟩ := by
  induction lists generalizing older with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    cases rest <;> rfl
  | cons values lists ih =>
    have hlen : ((transitionCode n).list.encode values).length +
        (PrefixCode.encodeItems (transitionCode n).list lists).length ≤ cap := by
      simpa only [PrefixCode.encodeItems, List.length_append] using hs
    obtain ⟨i, hi, ht⟩ := list_run values older
      ((PrefixCode.encodeItems (transitionCode n).list lists).map bitToSymbol ++ rest)
    obtain ⟨j, hj, hu⟩ := ih ((((transitionCode n).list.encode values).map bitToSymbol).reverse ++ older) (by omega)
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs PreservingListSkip.machine
      (Repeat.machine PreservingListSkip.machine lists.length) _ _ _ i j .accept ht hu
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show ((transitionCode n).list.encode values).length ≤ cap by omega))
      (show ((transitionCode n).list.encode values).length ≤ cap by omega)
    refine ⟨k, ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one] at hj ⊢
      omega
    · simpa [Repeat.machine, PrefixCode.encodeItems, List.map_append, List.reverse_append, List.append_assoc] using hv

def machine : TM 37 := Repeat.machine PreservingListSkip.machine 4

theorem run (row : Row n) (older rest : List Symbol) :
    ∃ k, k ≤ 8 * ((rowCode n).encode row).length * ((rowCode n).encode row).length + 1 ∧
      steps machine ⟨.running machine.start, fromRight older (((rowCode n).encode row).map bitToSymbol ++ rest)⟩ k =
        ⟨.halted .accept, fromRight ((((rowCode n).encode row).map bitToSymbol).reverse ++ older) rest⟩ := by
  have hlen : (TransitionRow.lists row).length = 4 := rfl
  have he := TransitionRow.encode_lists n row
  obtain ⟨k, hk, ht⟩ := lists_run (TransitionRow.lists row) older rest ((rowCode n).encode row).length (by simp only [he, Nat.le_refl])
  simp only [hlen, he, Nat.reduceMul] at hk ht
  exact ⟨k, hk, ht⟩

end PNP.Complexity.PreservingRowSkip
