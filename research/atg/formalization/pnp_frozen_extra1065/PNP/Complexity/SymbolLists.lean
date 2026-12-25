import PNP.Complexity.ClassifiedRows

/-! Select one of the four canonical transition lists without changing any
master bit. A finite entry state specifies the observed tape symbol; the
caller must obtain that symbol from the physical tape. -/

namespace PNP.Complexity.SymbolLists

open PNP.Strings PNP.TM Encoding SegmentScan Tape UniversalBoundedNP

def done : Fin 28 := 27
def embed (r : Fin 3) (q : Fin 9) : Fin 28 := ⟨9 * r.val + q.val, by omega⟩
def entry (count : Nat) (h : count ≤ 3) : Fin 28 :=
  if count = 0 then done else ⟨9 * (count - 1), by omega⟩
def symbolEntry (s : Symbol) : Fin 28 := entry (encodeSymbol s) (by have := encodeSymbol_lt s; omega)
def resume (r : Fin 3) : HaltState → MachineState 28
  | .accept => .running (entry r.val (by omega))
  | .reject => .halted .reject

def machine : TM 28 where
  start := symbolEntry .zero
  transition := fun q s =>
    if h : q.val < 27 then
      let r : Fin 3 := ⟨q.val / 9, by omega⟩
      let tr := PreservingListSkip.machine.transition ⟨q.val % 9, by omega⟩ s
      ⟨Subroutine.mapState (embed r) (resume r) tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

theorem embed_transition (r : Fin 3) (q : Fin 9) (s : Symbol) :
    machine.transition (embed r q) s =
      ⟨Subroutine.mapState (embed r) (resume r) (PreservingListSkip.machine.transition q s).nextState,
        (PreservingListSkip.machine.transition q s).write, (PreservingListSkip.machine.transition q s).move⟩ := by
  have hm : (9 * r.val + q.val) % 9 = q.val := by omega
  have hd : (9 * r.val + q.val) / 9 = r.val := by omega
  simp only [machine, embed, show 9 * r.val + q.val < 27 by omega, ↓reduceDIte, hm, hd, Fin.eta]

theorem entry_succ (count : Nat) (h : count + 1 ≤ 3) :
    entry (count + 1) h = embed ⟨count, by omega⟩ PreservingListSkip.machine.start := by
  simp [entry, embed, PreservingListSkip.machine]

/-- The disjoint encoded lengths give a quadratic bound for the whole
skipped prefix. No fresh workspace or host-language cursor is supplied. -/
theorem lists_run (lists : List (List (Transition n))) (h : lists.length ≤ 3) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * (PrefixCode.encodeItems (transitionCode n).list lists).length *
      (PrefixCode.encodeItems (transitionCode n).list lists).length ∧
      steps machine ⟨.running (entry lists.length h),
        fromRight older ((PrefixCode.encodeItems (transitionCode n).list lists).map bitToSymbol ++ rest)⟩ k =
        ⟨.running done, fromRight
          (((PrefixCode.encodeItems (transitionCode n).list lists).map bitToSymbol).reverse ++ older) rest⟩ := by
  induction lists generalizing older with
  | nil => exact ⟨0, by simp [PrefixCode.encodeItems], rfl⟩
  | cons values lists ih =>
    obtain ⟨a, ha, h0⟩ := PreservingRowSkip.list_run values older
      ((PrefixCode.encodeItems (transitionCode n).list lists).map bitToSymbol ++ rest)
    let r : Fin 3 := ⟨lists.length, by simp only [List.length_cons] at h; omega⟩
    obtain ⟨b, hb, h1⟩ := Subroutine.bounded_run PreservingListSkip.machine machine (embed r) (resume r)
      (embed_transition r) _ _ a .accept h0
    obtain ⟨c, hc, h2⟩ := ih (by simp only [List.length_cons] at h; omega)
      ((((transitionCode n).list.encode values).map bitToSymbol).reverse ++ older)
    refine ⟨b + c, ?_, ?_⟩
    · simp only [PrefixCode.encodeItems, List.length_append, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at ha hc ⊢
      omega
    · rw [steps_add]
      have hi := entry_succ lists.length h
      simp only [List.length_cons, hi, PrefixCode.encodeItems, List.map_append, List.append_assoc]
      rw [h1]
      simpa only [resume, r, List.reverse_append, List.append_assoc] using h2

def skipped (row : Row n) : Symbol → List (List (Transition n))
  | .zero => []
  | .one => [row.1]
  | .blank => [row.1, row.2.1]
  | .mark => [row.1, row.2.1, row.2.2.1]

def following (row : Row n) : Symbol → List (List (Transition n))
  | .zero => [row.2.1, row.2.2.1, row.2.2.2]
  | .one => [row.2.2.1, row.2.2.2]
  | .blank => [row.2.2.2]
  | .mark => []

def beforeBits (row : Row n) (s : Symbol) := PrefixCode.encodeItems (transitionCode n).list (skipped row s)
def afterBits (row : Row n) (s : Symbol) := PrefixCode.encodeItems (transitionCode n).list (following row s)

theorem skipped_length (row : Row n) (s : Symbol) : (skipped row s).length = encodeSymbol s := by
  cases s <;> rfl

theorem split (row : Row n) (s : Symbol) :
    beforeBits row s ++ (transitionCode n).list.encode (row.get s) ++ afterBits row s = (rowCode n).encode row := by
  cases s <;> simp [beforeBits, afterBits, skipped, following, Row.get, rowCode, PrefixCode.prod,
    PrefixCode.encodeItems, List.append_assoc]

def rowCursor (row : Row n) (s : Symbol) (older rest : List Symbol) : Tape :=
  fromRight (((beforeBits row s).map bitToSymbol).reverse ++ older)
    (((transitionCode n).list.encode (row.get s) ++ afterBits row s).map bitToSymbol ++ rest)

theorem row_run (row : Row n) (s : Symbol) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * ((rowCode n).encode row).length * ((rowCode n).encode row).length ∧
      steps machine ⟨.running (symbolEntry s), fromRight older (((rowCode n).encode row).map bitToSymbol ++ rest)⟩ k =
        ⟨.running done, rowCursor row s older rest⟩ := by
  obtain ⟨k, hk, ht⟩ := lists_run (skipped row s) (by rw [skipped_length]; have := encodeSymbol_lt s; omega) older
    (((transitionCode n).list.encode (row.get s) ++ afterBits row s).map bitToSymbol ++ rest)
  have hb : (beforeBits row s).length ≤ ((rowCode n).encode row).length := by
    rw [← split row s, List.length_append, List.length_append]; omega
  refine ⟨k, Nat.le_trans hk (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hb), ?_⟩
  rw [← split row s]
  simpa only [skipped_length, beforeBits, List.append_assoc, List.map_append, symbolEntry, rowCursor] using ht

def masterBefore (M : EffNTM n) (q : Fin n) (s : Symbol) : BitString :=
  MasterRows.before M q ++ beforeBits (rowOf M q) s

def masterAfter (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat) : BitString :=
  afterBits (rowOf M q) s ++ MasterRows.after M q bits clock

theorem choices_eq (M : EffNTM n) (q : Fin n) (s : Symbol) : (rowOf M q).get s = M.choices q s := by
  cases s <;> rfl

theorem master_split (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat) :
    masterBefore M q s ++ (transitionCode n).list.encode (M.choices q s) ++ masterAfter M q s bits clock =
      instanceCode.encode (⟨n, M⟩, bits, clock) := by
  rw [← choices_eq]
  have h := MasterRows.split M q bits clock
  rw [← split (rowOf M q) s] at h
  simpa only [masterBefore, masterAfter, List.append_assoc] using h

def cursor (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat) (later : List Symbol) : Tape :=
  RemoteCounter.layout (masterBefore M q s) 0 q.val []
    (((transitionCode n).list.encode (M.choices q s) ++ masterAfter M q s bits clock).map bitToSymbol ++ .mark :: later)

theorem master_run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat) (later : List Symbol) :
    ∃ k, k ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length *
      (instanceCode.encode (⟨n, M⟩, bits, clock)).length ∧
      steps machine ⟨.running (symbolEntry s), MasterRows.cursor M q bits clock later⟩ k =
        ⟨.running done, cursor M q s bits clock later⟩ := by
  obtain ⟨k, hk, ht⟩ := row_run (rowOf M q) s
    (((MasterRows.before M q).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame 0 q.val [])
    ((MasterRows.after M q bits clock).map bitToSymbol ++ .mark :: later)
  have hb : ((rowCode n).encode (rowOf M q)).length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length := by
    rw [← MasterRows.split M q bits clock, List.length_append, List.length_append]; omega
  refine ⟨k, Nat.le_trans hk (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hb), ?_⟩
  simpa only [MasterRows.cursor, cursor, rowCursor, masterBefore, masterAfter, RemoteCounter.layout,
    List.map_append, List.reverse_append, List.append_assoc, choices_eq] using ht

theorem done_step (tape : Tape) : step machine ⟨.running done, tape⟩ = ⟨.halted .reject, tape⟩ := by
  cases tape <;> rfl

end PNP.Complexity.SymbolLists
