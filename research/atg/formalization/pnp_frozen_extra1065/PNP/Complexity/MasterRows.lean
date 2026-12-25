import PNP.Complexity.PreservingRowSelect
import PNP.Complexity.InstanceNavigation
import PNP.Complexity.MasterTransition

/-! Select the current running state's actual canonical row from the master
start. State and description bits are restored; the following navigation
workspace is arbitrary and remains untouched. State classification is a
separate obligation: this contract selects a running state, not a halt code. -/

namespace PNP.Complexity.MasterRows

open PNP.Strings PNP.TM UniversalBoundedNP SegmentScan Tape

def headers : TM 3 where
  start := 0
  transition := fun q s => match s with
    | .one => ⟨.running q, .one, .right⟩
    | .zero => if h : q.val < 2 then ⟨.running ⟨q.val + 1, by omega⟩, .zero, .right⟩
      else ⟨.halted .accept, .zero, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

private theorem header (q : Fin 3) (value : Nat) (older rest : List Symbol) :
    steps headers ⟨.running q, fromRight older (List.replicate value .one ++ .zero :: rest)⟩ (value + 1) =
      ⟨(headers.transition q .zero).nextState, fromRight (.zero :: (List.replicate value .one ++ older)) rest⟩ := by
  have h0 := scan_right headers q id (List.replicate value .one) older (.zero :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_right headers q .zero .zero (headers.transition q .zero).nextState
    (List.replicate value .one ++ older) rest (by by_cases h : q.val < 2 <;> simp [headers, h])
  rw [steps_add, h0]
  exact h1

def headerBits (n start : Nat) : BitString :=
  PrefixCode.encodeNat n ++ PrefixCode.encodeNat start ++ PrefixCode.encodeNat n

theorem headers_exact (n start : Nat) (older rest : List Symbol) :
    steps headers ⟨.running 0, fromRight older ((headerBits n start).map bitToSymbol ++ rest)⟩
      (2 * n + start + 3) =
      ⟨.halted .accept, fromRight (((headerBits n start).map bitToSymbol).reverse ++ older) rest⟩ := by
  have h0 := header 0 n older (List.replicate start .one ++ .zero :: (List.replicate n .one ++ .zero :: rest))
  have h1 := header 1 start (.zero :: (List.replicate n .one ++ older))
    (List.replicate n .one ++ .zero :: rest)
  have h2 := header 2 n (.zero :: (List.replicate start .one ++ .zero :: (List.replicate n .one ++ older))) rest
  have ht : steps headers ⟨.running 0, fromRight older
      (List.replicate n .one ++ .zero :: (List.replicate start .one ++ .zero :: (List.replicate n .one ++ .zero :: rest)))⟩
      ((n + 1) + (start + 1) + (n + 1)) =
      ⟨.halted .accept, fromRight (.zero :: (List.replicate n .one ++ .zero ::
        (List.replicate start .one ++ .zero :: (List.replicate n .one ++ older)))) rest⟩ := by
    exact chain (chain h0 h1) h2
  simpa [headerBits, PrefixCode.encodeNat, bitToSymbol, List.reverse_append, List.reverse_cons,
    List.append_assoc, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

def machine : TM 53 := seq headers PreservingRowSelect.machine

def skipped (M : EffNTM n) (state : Fin n) : List (Row n) := (List.ofFn (rowOf M)).take state.val
def following (M : EffNTM n) (state : Fin n) : List (Row n) := (List.ofFn (rowOf M)).drop (state.val + 1)

theorem rows_split (M : EffNTM n) (state : Fin n) :
    List.ofFn (rowOf M) = skipped M state ++ rowOf M state :: following M state := by
  have hs := List.take_append_drop state.val (List.ofFn (rowOf M))
  rw [List.drop_eq_getElem_cons (by simp)] at hs
  simpa only [List.getElem_ofFn, Fin.eta] using hs.symm

theorem skipped_length (M : EffNTM n) (state : Fin n) : (skipped M state).length = state.val := by
  exact List.length_take_of_le (by simp)

theorem encode_append (c : PrefixCode α) (xs ys : List α) :
    PrefixCode.encodeItems c (xs ++ ys) = PrefixCode.encodeItems c xs ++ PrefixCode.encodeItems c ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [PrefixCode.encodeItems, ih, List.append_assoc]

def before (M : EffNTM n) (state : Fin n) : BitString :=
  headerBits n M.start.val ++ PrefixCode.encodeItems (rowCode n) (skipped M state)

def after (M : EffNTM n) (state : Fin n) (bits : BitString) (clock : Nat) : BitString :=
  PrefixCode.encodeItems (rowCode n) (following M state) ++ (PrefixCode.bits.prod PrefixCode.nat).encode (bits, clock)

theorem split (M : EffNTM n) (state : Fin n) (bits : BitString) (clock : Nat) :
    before M state ++ (rowCode n).encode (rowOf M state) ++ after M state bits clock =
      instanceCode.encode (⟨n, M⟩, bits, clock) := by
  change _ = encodeMachine ⟨n, M⟩ ++ (PrefixCode.bits.prod PrefixCode.nat).encode (bits, clock)
  simp only [encodeMachine, PrefixCode.list, List.length_ofFn]
  rw [rows_split M state, encode_append]
  simp [before, after, headerBits, PrefixCode.encodeItems, List.append_assoc]

def cursor (M : EffNTM n) (state : Fin n) (bits : BitString) (clock : Nat) (later : List Symbol) : Tape :=
  RemoteCounter.layout (before M state) 0 state.val []
    ((((rowCode n).encode (rowOf M state) ++ after M state bits clock).map bitToSymbol) ++ .mark :: later)

/-- The state value is read from tape by a fixed machine. The semantic split
    identifies its actual output position rather than supplying that position
    as an input hypothesis. -/
theorem run (M : EffNTM n) (state : Fin n) (bits : BitString) (clock : Nat) (later : List Symbol) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      steps machine ⟨.running machine.start,
        MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) state.val later⟩ k =
        ⟨.halted .accept, cursor M state bits clock later⟩ := by
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  let H := headerBits n M.start.val
  let W := PrefixCode.encodeItems (rowCode n) (skipped M state)
  let T := ((rowCode n).encode (rowOf M state) ++ after M state bits clock).map bitToSymbol ++ .mark :: later
  have he : H ++ W ++ (rowCode n).encode (rowOf M state) ++ after M state bits clock =
      instanceCode.encode (⟨n, M⟩, bits, clock) := split M state bits clock
  have hlen := congrArg List.length he
  simp only [List.length_append] at hlen
  have hH : H.length = 2 * n + M.start.val + 3 := by simp [H, headerBits]; omega
  have h0 := headers_exact n M.start.val (.mark :: RetainedStart.stateFrame state.val) (W.map bitToSymbol ++ T)
  obtain ⟨b, rest, hr⟩ := PreservingRowSelect.row_nonempty (rowOf M state)
  have ht : T = bitToSymbol b :: ((rest ++ after M state bits clock).map bitToSymbol ++ .mark :: later) := by
    simp [T, hr]
  obtain ⟨j, hj, h1⟩ := PreservingRowSelect.run_capped (skipped M state) H 0 b []
    ((rest ++ after M state bits clock).map bitToSymbol ++ .mark :: later) N (by change H.length + W.length ≤ N; omega)
    (by rw [skipped_length]; have hq := state.isLt; omega)
  rw [skipped_length] at hj h1
  have h1' : steps PreservingRowSelect.machine ⟨.running PreservingRowSelect.machine.start,
      fromRight (((H.map bitToSymbol).reverse) ++ .mark :: RetainedStart.stateFrame state.val) (W.map bitToSymbol ++ T)⟩ j =
      ⟨.halted .accept, cursor M state bits clock later⟩ := by
    simpa [cursor, before, H, W, ht, hr, RemoteCounter.layout, RemoteCounter.frame, RetainedStart.stateFrame] using h1
  obtain ⟨k, hk, h2⟩ := seq_bounded_runs headers PreservingRowSelect.machine _ _ _
    (2 * n + M.start.val + 3) j .accept h0 h1'
  refine ⟨k, ?_, ?_⟩
  · have hq : state.val + 1 ≤ N + 1 := by have hi := state.isLt; omega
    have hW : W.length ≤ N := by omega
    have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hW) hW
    have hc := Nat.mul_le_mul_right (4 * N + 6) hq
    change j ≤ 8 * W.length * W.length + (state.val + 1) * (4 * N + 6) at hj
    change k ≤ 20 * (N + 1) * (N + 1)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm] at hsq hc hj ⊢
    omega
  · have hin : fromRight (.mark :: RetainedStart.stateFrame state.val)
        ((headerBits n M.start.val).map bitToSymbol ++ (W.map bitToSymbol ++ T)) =
        MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) state.val later := by
      rw [← he]
      simp [MasterTransition.masterTape, H, T, List.map_append, List.append_assoc]
    rw [hin] at h2
    exact h2

/-- Reuse after a previous state update left surplus explicit blanks. -/
theorem run_equiv (M : EffNTM n) (state : Fin n) (bits : BitString) (clock : Nat)
    (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) state.val later)) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .accept ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape (cursor M state bits clock later) := by
  obtain ⟨k, hk, ht⟩ := run M state bits clock later
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

def visitMachine : TM 74 := seq MasterRoute.visit machine

theorem visit_run (M : EffNTM n) (state : Fin n) (bits : BitString) (clock spare index : Nat)
    (data : List Symbol) (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) :
    ∃ k, k ≤ 90 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) ∧
      steps visitMachine ⟨.running visitMachine.start,
        InstanceNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits spare index clock
          (RetainedStart.stateFrame state.val) data⟩ k =
        ⟨.halted .accept, cursor M state bits clock
          (MasterRoute.continuation spare index clock L.bound L.gap L.used bits L.word data)⟩ := by
  have hp : instanceCode.parse (instanceCode.encode (⟨n, M⟩, bits, clock)) = some ((⟨n, M⟩, bits, clock), []) := by
    simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) []
  obtain ⟨i, hi, h0⟩ := L.visit_run bits spare index clock (RetainedStart.stateFrame state.val) data hc
    (InstanceNavigation.parsed_length _ bits clock M hp)
  obtain ⟨j, hj, h1⟩ := run M state bits clock (MasterRoute.continuation spare index clock L.bound L.gap L.used bits L.word data)
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs MasterRoute.visit machine _ _ _ i j .accept h0 h1
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hn : N + 1 ≤ N + 5 := by omega
  have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hn) hn
  refine ⟨k, ?_, ht⟩
  change k ≤ 90 * (N + 5) * (N + 5)
  change i ≤ 70 * (N + 5) * (N + 5) at hi
  change j ≤ 20 * (N + 1) * (N + 1) at hj
  simp only [Nat.mul_assoc] at hb hi hj ⊢
  omega

def rawMachine : TM 1099 := seq InstanceStart.machine visitMachine

/-- Raw initialization now physically reaches the actual nonzero start row,
    with state, binary master, and installed return address preserved. -/
theorem raw_run (M : EffNTM n) (bits : BitString) (clock : Nat) :
    ∃ (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock))) (k : Nat),
      k ≤ 154000 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) ∧
      steps rawMachine (initConfig rawMachine (instanceCode.encode (⟨n, M⟩, bits, clock))) k =
        ⟨.halted .accept, cursor M M.start bits clock
          (MasterRoute.continuation clock (clock + 1) clock L.bound L.gap L.used bits L.word
            (RegisteredWindow.windowData bits clock))⟩ := by
  have hp : instanceCode.parse (instanceCode.encode (⟨n, M⟩, bits, clock)) = some ((⟨n, M⟩, bits, clock), []) := by
    simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) []
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout _ bits clock M hp
  obtain ⟨i, hi, h0⟩ := InstanceStart.parsed_run _ bits clock M hp
  rw [InstanceNavigation.initial_tape] at h0
  have hl := InstanceNavigation.parsed_length _ bits clock M hp
  obtain ⟨j, hj, h1⟩ := visit_run M M.start bits clock clock (clock + 1)
    (RegisteredWindow.windowData bits clock) L (by omega)
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs InstanceStart.machine visitMachine _ _ _ i j .accept h0 h1
  refine ⟨L, k, ?_, ht⟩
  rw [InstanceStart.timePolynomial_eval] at hi
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hs := Nat.mul_le_mul_left ((N + 5) * (N + 5)) (show 1 ≤ N + 5 by omega)
  change k ≤ 154000 * (N + 5) * (N + 5) * (N + 5)
  change i ≤ 153000 * (N + 5) * (N + 5) * (N + 5) at hi
  change j ≤ 90 * (N + 5) * (N + 5) at hj
  simp only [Nat.mul_one, Nat.mul_assoc] at hi hj hs ⊢
  omega

end PNP.Complexity.MasterRows
