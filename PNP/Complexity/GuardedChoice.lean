import PNP.TM.StrictChoiceGuard
import PNP.TM.PreservingChoiceLookup
import PNP.Complexity.SymbolLists

/-! Strict selection inside the actual canonical transition list. The
exterior register contains a certificate index, replacing the old simulated
state after row/list selection. Loading that index is a separate obligation.
The successful exit preserves the master and the index and is exactly the
cursor consumed by the remote transition decoder. -/

namespace PNP.Complexity.GuardedChoice

open PNP.Strings PNP.TM Encoding SegmentScan Tape UniversalBoundedNP

def tailMachine : TM 15 := seq PreservingChoiceLookup.field PreservingChoiceLookup.machine
def machine : TM 31 := seq StrictChoiceGuard.machine tailMachine

def input (before : BitString) (index : Nat) (values : List Nat) (older rest : List Symbol) : Tape :=
  RemoteCounter.layout (before ++ [false]) 0 index older
    ((PrefixCode.nat.list.encode values).map bitToSymbol ++ rest)

def selected (before : BitString) (count : Nat) (pre : List Nat) (value : Nat)
    (older rest : List Symbol) : Tape :=
  RemoteCounter.layout (before ++ [false] ++ PrefixCode.encodeNat count ++ PrefixCode.encodeItems PrefixCode.nat pre)
    0 pre.length older ((PrefixCode.encodeNat value).map bitToSymbol ++ rest)

theorem input_eq (before : BitString) (index : Nat) (values : List Nat) (older rest : List Symbol) :
    input before index values older rest = StrictChoiceGuard.input before index values.length older
      ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest) := by
  simp [input, StrictChoiceGuard.input, StrictChoiceGuard.layout, PrefixCode.list, PrefixCode.encodeNat, bitToSymbol]

/-- A complete strict guard/header/lookup composition. The suffix may begin
with another counted list, so it cannot serve as an end-of-list sentinel. -/
theorem run (before : BitString) (pre : List Nat) (value : Nat) (post : List Nat)
    (older rest : List Symbol) (cap : Nat)
    (hsize : before.length + 1 + (PrefixCode.nat.list.encode (pre ++ value :: post)).length ≤ cap) :
    ∃ k, k ≤ 20 * (cap + 1) * (cap + 1) ∧
      steps machine ⟨.running machine.start, input before pre.length (pre ++ value :: post) older rest⟩ k =
        ⟨.halted .accept, selected before (pre ++ value :: post).length pre value older
          ((PrefixCode.encodeItems PrefixCode.nat post).map bitToSymbol ++ rest)⟩ := by
  let values := pre ++ value :: post
  let P := before ++ [false] ++ PrefixCode.encodeNat values.length
  let R := (PrefixCode.encodeItems PrefixCode.nat post).map bitToSymbol ++ rest
  have hcount : pre.length < values.length := by simp [values]
  have hlen : before.length + 1 + (values.length + 1) +
      (PrefixCode.encodeItems PrefixCode.nat pre).length + (value + 1) +
      (PrefixCode.encodeItems PrefixCode.nat post).length ≤ cap := by
    simpa [values, PrefixCode.list, MasterRows.encode_append, PrefixCode.encodeItems,
      PrefixCode.nat, Nat.add_assoc] using hsize
  obtain ⟨a, ha, h0⟩ := StrictChoiceGuard.valid before pre.length values.length older
    ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest) hcount
  rw [← input_eq] at h0
  have h1 := PreservingChoiceLookup.field_run values.length
    (((before ++ [false]).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame 0 pre.length older)
    ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)
  have h1' : steps PreservingChoiceLookup.field ⟨.running PreservingChoiceLookup.field.start,
      input before pre.length values older rest⟩ (values.length + 1) =
      ⟨.halted .accept, RemoteCounter.layout P 0 pre.length older
        ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)⟩ := by
    simpa only [input, RemoteCounter.layout, P, PrefixCode.list, List.map_append,
      List.reverse_append, List.append_assoc] using h1
  obtain ⟨b, later, hv⟩ := PreservingChoiceLookup.nat_nonempty value
  obtain ⟨c, hc, h2⟩ := PreservingChoiceLookup.run_capped pre P 0 b older (later.map bitToSymbol ++ R) cap
    (by simp only [P, List.length_append, List.length_cons, List.length_nil, PrefixCode.encodeNat_length]; omega)
    (by omega)
  have h2' : steps PreservingChoiceLookup.machine ⟨.running PreservingChoiceLookup.machine.start,
      RemoteCounter.layout P 0 pre.length older
        ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)⟩ c =
      ⟨.halted .accept, selected before values.length pre value older R⟩ := by
    simpa [values, selected, P, R, MasterRows.encode_append, PrefixCode.encodeItems, PrefixCode.nat,
      hv, List.append_assoc] using h2
  obtain ⟨d, hd, h3⟩ := seq_bounded_runs PreservingChoiceLookup.field PreservingChoiceLookup.machine
    _ _ _ (values.length + 1) c .accept h1' h2'
  obtain ⟨k, hk, h4⟩ := seq_bounded_runs StrictChoiceGuard.machine tailMachine _ _ _ a d .accept h0 h3
  refine ⟨k, ?_, h4⟩
  have hi : pre.length ≤ cap := by omega
  have hb : before.length + 1 ≤ cap + 1 := by omega
  have hi' : pre.length + 1 ≤ cap + 1 := by omega
  have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hi) hi
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hi'
  have hlookup := Nat.mul_le_mul_left (4 * cap + 5) hi'
  rw [Nat.mul_comm (pre.length + 1)] at hc
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at ha hc hsq hprod hlookup ⊢
  omega

/-- Invalid indices stop at the count terminator, before the payload. The
bound is independent of the excess index length. -/
theorem reject (before : BitString) (values : List Nat) (excess : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * values.length * values.length + 2 * (before.length + 1) * values.length + 5 * values.length + 1 ∧
      steps machine ⟨.running machine.start, input before (values.length + excess) values older rest⟩ k =
        ⟨.halted .reject, StrictChoiceGuard.layout (before ++ [false]) values.length excess 0 older
          ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)⟩ := by
  obtain ⟨a, ha, ht⟩ := StrictChoiceGuard.invalid before values.length excess older
    ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)
  rw [← input_eq] at ht
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject StrictChoiceGuard.machine tailMachine _ _ a ht
  exact ⟨k, Nat.le_trans hk ha, hu⟩

theorem items_encoding (values : List (Transition n)) :
    PrefixCode.encodeItems PrefixCode.nat (values.map encodeTransition) =
      PrefixCode.encodeItems (transitionCode n) values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    change PrefixCode.encodeNat (encodeTransition value) ++ _ = PrefixCode.encodeNat (encodeTransition value) ++ _
    rw [ih]

private theorem append_items_ends {α : Type} (code : PrefixCode α)
    (hc : ∀ x, ∃ p, code.encode x = p ++ [false]) (values : List α)
    (before : BitString) (hb : ∃ p, before = p ++ [false]) :
    ∃ p, before ++ PrefixCode.encodeItems code values = p ++ [false] := by
  induction values generalizing before with
  | nil => simpa [PrefixCode.encodeItems] using hb
  | cons value values ih =>
    obtain ⟨p, hp⟩ := hc value
    simpa only [PrefixCode.encodeItems, List.append_assoc] using ih (before ++ code.encode value)
      ⟨before ++ p, by simp [hp, List.append_assoc]⟩

private theorem list_ends (values : List (Transition n)) :
    ∃ p, (transitionCode n).list.encode values = p ++ [false] := by
  exact append_items_ends (transitionCode n)
    (fun tr => ⟨List.replicate (encodeTransition tr) true, rfl⟩) values
    (PrefixCode.encodeNat values.length) ⟨List.replicate values.length true, rfl⟩

private theorem row_ends (row : Row n) : ∃ p, (rowCode n).encode row = p ++ [false] := by
  obtain ⟨p, hp⟩ := list_ends row.2.2.2
  refine ⟨(transitionCode n).list.encode row.1 ++ (transitionCode n).list.encode row.2.1 ++
    (transitionCode n).list.encode row.2.2.1 ++ p, ?_⟩
  simp [rowCode, PrefixCode.prod, hp, List.append_assoc]

/-- Every actual list cursor has the zero predecessor required by the
guard, including the first list in the first row. -/
theorem masterBefore_ends (M : EffNTM n) (q : Fin n) (s : Symbol) :
    ∃ p, SymbolLists.masterBefore M q s = p ++ [false] := by
  have hh : ∃ p, MasterRows.headerBits n M.start.val = p ++ [false] :=
    ⟨PrefixCode.encodeNat n ++ PrefixCode.encodeNat M.start.val ++ List.replicate n true,
      by simp [MasterRows.headerBits, PrefixCode.encodeNat, List.append_assoc]⟩
  have hr := append_items_ends (rowCode n) row_ends (MasterRows.skipped M q) _ hh
  exact append_items_ends (transitionCode n).list list_ends (SymbolLists.skipped (rowOf M q) s) _ hr

def preparedCursor (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock index : Nat)
    (later : List Symbol) : Tape :=
  RemoteCounter.layout (SymbolLists.masterBefore M q s) 0 index []
    (((transitionCode n).list.encode (M.choices q s) ++ SymbolLists.masterAfter M q s bits clock).map bitToSymbol ++ .mark :: later)

def fieldBefore (M : EffNTM n) (q : Fin n) (s : Symbol) (pre : List (Transition n)) : BitString :=
  SymbolLists.masterBefore M q s ++ PrefixCode.encodeNat (M.choices q s).length ++
    PrefixCode.encodeItems (transitionCode n) pre

def fieldAfter (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat)
    (post : List (Transition n)) : BitString :=
  PrefixCode.encodeItems (transitionCode n) post ++ SymbolLists.masterAfter M q s bits clock

theorem field_split (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat)
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hchoices : M.choices q s = pre ++ tr :: post) :
    fieldBefore M q s pre ++ PrefixCode.encodeNat (encodeTransition tr) ++ fieldAfter M q s bits clock post =
      instanceCode.encode (⟨n, M⟩, bits, clock) := by
  have ht := SymbolLists.master_split M q s bits clock
  simpa [fieldBefore, fieldAfter, hchoices, PrefixCode.list, MasterRows.encode_append,
    PrefixCode.encodeItems, transitionCode, List.append_assoc] using ht

theorem master_run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat)
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n)) (later : List Symbol)
    (hchoices : M.choices q s = pre ++ tr :: post) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      steps machine ⟨.running machine.start, preparedCursor M q s bits clock pre.length later⟩ k =
        ⟨.halted .accept, MasterTransition.cursor (fieldBefore M q s pre)
          (fieldAfter M q s bits clock post) pre.length tr later⟩ := by
  obtain ⟨p, hp⟩ := masterBefore_ends M q s
  have hsize : p.length + 1 + (PrefixCode.nat.list.encode
      (pre.map encodeTransition ++ encodeTransition tr :: post.map encodeTransition)).length ≤
        (instanceCode.encode (⟨n, M⟩, bits, clock)).length := by
    have ht := congrArg List.length (SymbolLists.master_split M q s bits clock)
    rw [hp] at ht
    rw [← List.map_cons, ← List.map_append, PreservingRowSkip.list_encoding, ← hchoices]
    simp only [List.length_append, List.length_cons, List.length_nil] at ht
    omega
  obtain ⟨k, hk, ht⟩ := run p (pre.map encodeTransition) (encodeTransition tr) (post.map encodeTransition) []
    ((SymbolLists.masterAfter M q s bits clock).map bitToSymbol ++ .mark :: later) _ hsize
  refine ⟨k, hk, ?_⟩
  have hm : pre.map encodeTransition ++ encodeTransition tr :: post.map encodeTransition =
      (M.choices q s).map encodeTransition := by rw [hchoices]; simp
  simp only [input, selected, hm, PreservingRowSkip.list_encoding, List.length_map, items_encoding, ← hp] at ht
  simpa only [preparedCursor, fieldBefore, fieldAfter, MasterTransition.cursor, RemoteTransition.inputTape,
    RemoteStateClear.inputTape, RemoteCounter.layout, RemoteCounter.frame, RetainedStart.stateFrame,
    PrefixCode.encodeNat, List.map_append, List.map_replicate, List.map_cons, List.map_nil, bitToSymbol,
    List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append] using ht

/-- The index is read from the exterior field, and the selected transition
is the corresponding element of this particular semantic choice list. -/
theorem indexed_run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock index : Nat)
    (later : List Symbol) (hi : index < (M.choices q s).length) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      steps machine ⟨.running machine.start, preparedCursor M q s bits clock index later⟩ k =
        ⟨.halted .accept, MasterTransition.cursor (fieldBefore M q s ((M.choices q s).take index))
          (fieldAfter M q s bits clock ((M.choices q s).drop (index + 1))) index (M.choices q s)[index] later⟩ := by
  have ht := List.take_append_drop index (M.choices q s)
  rw [List.drop_eq_getElem_cons hi] at ht
  have hl := List.length_take_of_le (Nat.le_of_lt hi)
  simpa only [hl] using master_run M q s bits clock ((M.choices q s).take index) (M.choices q s)[index]
    ((M.choices q s).drop (index + 1)) later ht.symm

theorem master_run_equiv (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat)
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n)) (later : List Symbol)
    (hchoices : M.choices q s = pre ++ tr :: post) (input : Tape)
    (hp : TapeEquiv input (preparedCursor M q s bits clock pre.length later)) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .accept ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (MasterTransition.cursor (fieldBefore M q s pre) (fieldAfter M q s bits clock post) pre.length tr later) := by
  obtain ⟨k, hk, ht⟩ := master_run M q s bits clock pre tr post later hchoices
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

theorem master_reject (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString)
    (clock excess : Nat) (later : List Symbol) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      (steps machine ⟨.running machine.start,
        preparedCursor M q s bits clock ((M.choices q s).length + excess) later⟩ k).state = .halted .reject := by
  obtain ⟨p, hp⟩ := masterBefore_ends M q s
  obtain ⟨k, hk, ht⟩ := reject p ((M.choices q s).map encodeTransition) excess []
    ((SymbolLists.masterAfter M q s bits clock).map bitToSymbol ++ .mark :: later)
  have hlen := congrArg List.length (SymbolLists.master_split M q s bits clock)
  rw [hp] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil, PrefixCode.list,
    PrefixCode.encodeNat_length] at hlen
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hc : (M.choices q s).length ≤ N := by dsimp only [N]; omega
  have hb : p.length + 1 ≤ N := by dsimp only [N]; omega
  have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hc
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_map] at hk
    change k ≤ 20 * (N + 1) * (N + 1)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hk hsq hprod ⊢
    omega
  · have hs := congrArg Config.state ht
    simpa only [input, preparedCursor, PreservingRowSkip.list_encoding, List.length_map, ← hp,
      List.map_append, List.append_assoc] using hs

theorem accepts_iff (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString)
    (clock index : Nat) (later : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, preparedCursor M q s bits clock index later⟩ k).state =
      .halted .accept) ↔ index < (M.choices q s).length := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases h : index < (M.choices q s).length
    · exact h
    exfalso
    obtain ⟨b, _, hb⟩ := master_reject M q s bits clock (index - (M.choices q s).length) later
    rw [Nat.add_sub_of_le (by omega)] at hb
    have he := congrArg Config.state (steps_eq_of_halted ⟨.accept, ha⟩ ⟨.reject, hb⟩)
    simp only [ha, hb] at he
    cases he
  · intro hi
    obtain ⟨k, _, ht⟩ := indexed_run M q s bits clock index later hi
    exact ⟨k, congrArg Config.state ht⟩

end PNP.Complexity.GuardedChoice
