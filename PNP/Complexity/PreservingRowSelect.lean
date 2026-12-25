import PNP.Complexity.PreservingRowSkip
import PNP.TM.RemoteCounter
import PNP.TM.Subroutine

/-! A fixed controller uses the exterior state as the number of rows to
skip. Every skipped row and the state field are restored at the selected
row. The contract assumes the requested row exists in a validated table. -/

namespace PNP.Complexity.PreservingRowSelect

open PNP.Strings PNP.TM UniversalBoundedNP SegmentScan

def counterEmbed (q : Fin 13) : Fin 50 := ⟨q.val, by omega⟩
def rowEmbed (q : Fin 37) : Fin 50 := ⟨13 + q.val, by omega⟩

def counterResume : HaltState → MachineState 50
  | .accept => .running (rowEmbed PreservingRowSkip.machine.start)
  | .reject => .halted .accept

def rowResume : HaltState → MachineState 50
  | .accept => .running (counterEmbed RemoteCounter.machine.start)
  | .reject => .halted .reject

def machine : TM 50 where
  start := counterEmbed RemoteCounter.machine.start
  transition := fun q s =>
    if h : q.val < 13 then
      let tr := RemoteCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState counterEmbed counterResume tr.nextState, tr.write, tr.move⟩
    else
      let tr := PreservingRowSkip.machine.transition ⟨q.val - 13, by omega⟩ s
      ⟨Subroutine.mapState rowEmbed rowResume tr.nextState, tr.write, tr.move⟩

theorem counter_transition (q : Fin 13) (s : Symbol) :
    machine.transition (counterEmbed q) s =
      ⟨Subroutine.mapState counterEmbed counterResume (RemoteCounter.machine.transition q s).nextState,
        (RemoteCounter.machine.transition q s).write, (RemoteCounter.machine.transition q s).move⟩ := by
  simp [machine, counterEmbed, q.isLt]

theorem row_transition (q : Fin 37) (s : Symbol) :
    machine.transition (rowEmbed q) s =
      ⟨Subroutine.mapState rowEmbed rowResume (PreservingRowSkip.machine.transition q s).nextState,
        (PreservingRowSkip.machine.transition q s).write, (PreservingRowSkip.machine.transition q s).move⟩ := by
  simp [machine, rowEmbed, show ¬ 13 + q.val < 13 by omega]

theorem row_nonempty (row : Row n) : ∃ b rest, (rowCode n).encode row = b :: rest := by
  have hp : 0 < ((rowCode n).encode row).length := by
    simp [rowCode, PrefixCode.prod, PrefixCode.list, PrefixCode.encodeNat_length]
    omega
  cases h : (rowCode n).encode row with
  | nil => simp [h] at hp
  | cons b rest => exact ⟨b, rest, rfl⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

/-- `rows` is the skipped prefix. The following binary cell belongs to the
    selected row in the canonical specialization. The cap is a proof budget,
    not a machine parameter. -/
theorem run_capped (rows : List (Row n)) (before : BitString) (used : Nat)
    (b : Bool) (older rest : List Symbol) (cap : Nat)
    (hs : before.length + (PrefixCode.encodeItems (rowCode n) rows).length ≤ cap)
    (hc : used + rows.length ≤ cap) :
    ∃ k, k ≤ 8 * (PrefixCode.encodeItems (rowCode n) rows).length * (PrefixCode.encodeItems (rowCode n) rows).length +
      (rows.length + 1) * (4 * cap + 6) ∧
      steps machine ⟨.running machine.start, RemoteCounter.layout before used rows.length older
        ((PrefixCode.encodeItems (rowCode n) rows).map bitToSymbol ++ bitToSymbol b :: rest)⟩ k =
        ⟨.halted .accept, RemoteCounter.layout (before ++ PrefixCode.encodeItems (rowCode n) rows)
          0 (used + rows.length) older (bitToSymbol b :: rest)⟩ := by
  induction rows generalizing before used with
  | nil =>
    have h0 := RemoteCounter.empty b before used older rest
    obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run RemoteCounter.machine machine counterEmbed counterResume
      counter_transition _ _ (2 * before.length + 2 * used + 5) .reject h0
    refine ⟨k, ?_, ?_⟩
    · simp only [PrefixCode.encodeItems, List.length_nil, Nat.add_zero, Nat.zero_add, Nat.one_mul] at hs hc ⊢
      omega
    · simpa [PrefixCode.encodeItems, counterResume] using ht
  | cons row rows ih =>
    let R := (PrefixCode.encodeItems (rowCode n) rows).map bitToSymbol ++ bitToSymbol b :: rest
    obtain ⟨first, later, hr⟩ := row_nonempty row
    have h0 := RemoteCounter.consume first before used rows.length older (later.map bitToSymbol ++ R)
    have h0' : steps RemoteCounter.machine ⟨.running RemoteCounter.machine.start,
        RemoteCounter.layout before used (rows.length + 1) older (((rowCode n).encode row).map bitToSymbol ++ R)⟩
        (2 * before.length + 2 * used + 5) = ⟨.halted .accept,
          RemoteCounter.layout before (used + 1) rows.length older (((rowCode n).encode row).map bitToSymbol ++ R)⟩ := by
      simpa only [hr, List.map_cons, List.cons_append] using h0
    obtain ⟨a, ha, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine counterEmbed counterResume
      counter_transition _ _ (2 * before.length + 2 * used + 5) .accept h0'
    obtain ⟨j, hj, h2⟩ := PreservingRowSkip.run row
      ((before.map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame (used + 1) rows.length older) R
    obtain ⟨d, hd, h3⟩ := Subroutine.bounded_run PreservingRowSkip.machine machine rowEmbed rowResume
      row_transition _ _ j .accept h2
    have hsize : before.length + ((rowCode n).encode row).length +
        (PrefixCode.encodeItems (rowCode n) rows).length ≤ cap := by
      simpa [PrefixCode.encodeItems, Nat.add_assoc] using hs
    obtain ⟨k, hk, h4⟩ := ih (before ++ (rowCode n).encode row) (used + 1) (by simpa using hsize) (by simp only [List.length_cons] at hc; omega)
    refine ⟨a + d + k, ?_, ?_⟩
    · have hused : used ≤ cap := by simp only [List.length_cons] at hc; omega
      simp only [PrefixCode.encodeItems, List.length_append, List.length_cons, Nat.add_mul, Nat.mul_add,
        Nat.one_mul, Nat.mul_assoc] at hj hk ⊢
      omega
    · have h := chain (chain h1 h3) (by
        simpa only [RemoteCounter.layout, R, rowResume, List.map_append, List.reverse_append,
          List.append_assoc] using h4)
      simpa [PrefixCode.encodeItems, counterResume, RemoteCounter.layout, R,
        List.map_append, List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end PNP.Complexity.PreservingRowSelect
