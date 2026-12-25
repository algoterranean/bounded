import PNP.TM.RemoteCounter
import PNP.TM.Subroutine
import PNP.PrefixCode

/-! Locate a unary field using an exterior index, preserving the index and
all skipped master bits. A strict counted-list guard must run first: this
routine alone does not distinguish adjacent lists. -/

namespace PNP.TM.PreservingChoiceLookup

open PNP.Strings SegmentScan

def field : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one => ⟨.running 0, .one, .right⟩
    | .zero => ⟨.halted .accept, .zero, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

theorem field_run (value : Nat) (older rest : List Symbol) :
    steps field ⟨.running field.start,
      fromRight older ((PrefixCode.encodeNat value).map bitToSymbol ++ rest)⟩ (value + 1) =
        ⟨.halted .accept, fromRight
          (((PrefixCode.encodeNat value).map bitToSymbol).reverse ++ older) rest⟩ := by
  have h0 := scan_right field 0 id (List.replicate value .one) older (.zero :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h1 := step_right field 0 .zero .zero (.halted .accept)
    (List.replicate value .one ++ older) rest rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have ht : steps field ⟨.running 0, fromRight older (List.replicate value .one ++ .zero :: rest)⟩
      (value + 1) = ⟨.halted .accept, fromRight (.zero :: (List.replicate value .one ++ older)) rest⟩ := by
    rw [steps_add, h0]; exact h1
  simpa [field, PrefixCode.encodeNat, bitToSymbol, List.reverse_append, List.reverse_cons,
    List.append_assoc] using ht

def counterEmbed (q : Fin 13) : Fin 14 := ⟨q.val, by omega⟩
def fieldEmbed (_ : Fin 1) : Fin 14 := ⟨13, by decide⟩
def counterResume : HaltState → MachineState 14
  | .accept => .running 13
  | .reject => .halted .accept
def fieldResume : HaltState → MachineState 14
  | .accept => .running (counterEmbed RemoteCounter.machine.start)
  | .reject => .halted .reject

def machine : TM 14 where
  start := counterEmbed RemoteCounter.machine.start
  transition := fun q s =>
    if h : q.val < 13 then
      let tr := RemoteCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState counterEmbed counterResume tr.nextState, tr.write, tr.move⟩
    else
      let tr := field.transition 0 s
      ⟨Subroutine.mapState fieldEmbed fieldResume tr.nextState, tr.write, tr.move⟩

theorem counter_transition (q : Fin 13) (s : Symbol) :
    machine.transition (counterEmbed q) s =
      ⟨Subroutine.mapState counterEmbed counterResume (RemoteCounter.machine.transition q s).nextState,
        (RemoteCounter.machine.transition q s).write, (RemoteCounter.machine.transition q s).move⟩ := by
  simp [machine, counterEmbed, q.isLt]

theorem field_transition (q : Fin 1) (s : Symbol) :
    machine.transition (fieldEmbed q) s =
      ⟨Subroutine.mapState fieldEmbed fieldResume (field.transition q s).nextState,
        (field.transition q s).write, (field.transition q s).move⟩ := by
  dsimp only [fieldEmbed, machine]
  simp only [Nat.lt_irrefl, ↓reduceDIte, field]

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem nat_nonempty (value : Nat) : ∃ b rest, PrefixCode.encodeNat value = b :: rest := by
  cases value <;> simp [PrefixCode.encodeNat, List.replicate_succ]

/-- The cap bounds the traversed master prefix and the restored counter.
It is only a proof parameter; the same fourteen states work for every cap. -/
theorem run_capped (values : List Nat) (before : BitString) (used : Nat)
    (b : Bool) (older rest : List Symbol) (cap : Nat)
    (hs : before.length + (PrefixCode.encodeItems PrefixCode.nat values).length ≤ cap)
    (hc : used + values.length ≤ cap) :
    ∃ k, k ≤ (PrefixCode.encodeItems PrefixCode.nat values).length +
      (values.length + 1) * (4 * cap + 5) ∧
      steps machine ⟨.running machine.start, RemoteCounter.layout before used values.length older
        ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ bitToSymbol b :: rest)⟩ k =
        ⟨.halted .accept, RemoteCounter.layout (before ++ PrefixCode.encodeItems PrefixCode.nat values)
          0 (used + values.length) older (bitToSymbol b :: rest)⟩ := by
  induction values generalizing before used with
  | nil =>
    have h0 := RemoteCounter.empty b before used older rest
    obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run RemoteCounter.machine machine counterEmbed counterResume
      counter_transition _ _ _ .reject h0
    refine ⟨k, ?_, ?_⟩
    · simp only [PrefixCode.encodeItems, List.length_nil, Nat.add_zero, Nat.zero_add, Nat.one_mul] at hs hc ⊢
      omega
    · simpa [PrefixCode.encodeItems, counterResume] using ht
  | cons value values ih =>
    let R := (PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ bitToSymbol b :: rest
    obtain ⟨first, later, hr⟩ := nat_nonempty value
    have h0 := RemoteCounter.consume first before used values.length older (later.map bitToSymbol ++ R)
    have h0' : steps RemoteCounter.machine ⟨.running RemoteCounter.machine.start,
        RemoteCounter.layout before used (values.length + 1) older ((PrefixCode.encodeNat value).map bitToSymbol ++ R)⟩
        (2 * before.length + 2 * used + 5) = ⟨.halted .accept,
          RemoteCounter.layout before (used + 1) values.length older ((PrefixCode.encodeNat value).map bitToSymbol ++ R)⟩ := by
      simpa only [hr, List.map_cons, List.cons_append] using h0
    obtain ⟨a, ha, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine counterEmbed counterResume
      counter_transition _ _ _ .accept h0'
    have h2 := field_run value
      ((before.map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame (used + 1) values.length older) R
    obtain ⟨d, hd, h3⟩ := Subroutine.bounded_run field machine fieldEmbed fieldResume
      field_transition _ _ _ .accept h2
    have hsize : before.length + (PrefixCode.encodeNat value).length +
        (PrefixCode.encodeItems PrefixCode.nat values).length ≤ cap := by
      simpa [PrefixCode.encodeItems, PrefixCode.nat, Nat.add_assoc] using hs
    obtain ⟨k, hk, h4⟩ := ih (before ++ PrefixCode.encodeNat value) (used + 1)
      (by simpa using hsize) (by simp only [List.length_cons] at hc; omega)
    refine ⟨a + d + k, ?_, ?_⟩
    · have hused : used ≤ cap := by simp only [List.length_cons] at hc; omega
      simp only [PrefixCode.encodeItems, PrefixCode.nat, List.length_append, PrefixCode.encodeNat_length,
        List.length_cons, Nat.add_mul, Nat.one_mul] at hk ⊢
      omega
    · have ht := chain (chain h1 h3) (by
        simpa only [RemoteCounter.layout, R, fieldResume, List.map_append, List.reverse_append,
          List.append_assoc] using h4)
      simpa [PrefixCode.encodeItems, PrefixCode.nat, counterResume, RemoteCounter.layout, R,
        List.map_append, List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

end PNP.TM.PreservingChoiceLookup
