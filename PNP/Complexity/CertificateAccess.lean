import PNP.Complexity.CertificateLists
import PNP.Complexity.GuardedChoice
import PNP.TM.MasterCertificateFront

/-! Read and consume a relevant certificate bit from the actual selected
list, returning to the same master cell with the exterior register intact.
The field stays binary and has constant length, so the established route
and selector contracts remain applicable after every access. -/

namespace PNP.Complexity.CertificateAccess

open PNP.Strings PNP.TM Encoding UniversalBoundedNP

def machine : TM 52 := MasterCertificateFront.machine

def cursor (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString)
    (clock index : Nat) (later : List Symbol) : Tape :=
  GuardedChoice.preparedCursor M q s bits clock index (cert.map bitToSymbol ++ .mark :: later)

theorem cursor_eq (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString)
    (clock index : Nat) (later : List Symbol) :
    cursor M q s bits cert clock index later =
      MasterCertificateFront.cursor (SymbolLists.masterBefore M q s)
        ((transitionCode n).list.encode (M.choices q s) ++ SymbolLists.masterAfter M q s bits clock)
        cert (RetainedStart.stateFrame index) later := by
  simp [cursor, GuardedChoice.preparedCursor, MasterCertificateFront.cursor,
    RemoteCounter.layout, RemoteCounter.frame, RetainedStart.stateFrame]

theorem run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString)
    (clock index : Nat) (later : List Symbol) :
    ∃ k, k ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 4 * cert.length + 12 ∧
      steps machine ⟨.running machine.start, cursor M q s bits cert clock index later⟩ k =
        ⟨.running (MasterCertificateFront.done (CertificateStream.front cert)),
          cursor M q s bits (CertificateStream.advance cert) clock index later⟩ := by
  let source := (transitionCode n).list.encode (M.choices q s) ++ SymbolLists.masterAfter M q s bits clock
  have hn : source ≠ [] := by
    have hl : 0 < source.length := by simp [source, PrefixCode.list, PrefixCode.encodeNat_length]; omega
    intro he; simp [he] at hl
  obtain ⟨b, after, he⟩ : ∃ b after, source = b :: after := by
    cases hs : source with
    | nil => contradiction
    | cons b after => exact ⟨b, after, rfl⟩
  have hl := congrArg List.length (SymbolLists.master_split M q s bits clock)
  rw [List.append_assoc, List.length_append] at hl
  change (SymbolLists.masterBefore M q s).length + source.length = _ at hl
  rw [he] at hl
  simp only [List.length_cons] at hl
  obtain ⟨k, hk, ht⟩ := MasterCertificateFront.run (SymbolLists.masterBefore M q s) after cert b
    (RetainedStart.stateFrame index) later
  refine ⟨k, by omega, ?_⟩
  rw [cursor_eq, cursor_eq]
  change steps machine ⟨.running machine.start,
    MasterCertificateFront.cursor (SymbolLists.masterBefore M q s) source cert (RetainedStart.stateFrame index) later⟩ k =
      ⟨.running (MasterCertificateFront.done (CertificateStream.front cert)),
        MasterCertificateFront.cursor (SymbolLists.masterBefore M q s) source
          (CertificateStream.advance cert) (RetainedStart.stateFrame index) later⟩
  rw [he]
  exact ht

/-- The actual observed-list exit is an entry, with no change of q to an
index yet. This operation preserves q and delivers one certificate bit. -/
theorem selected_run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString)
    (clock : Nat) (later : List Symbol) :
    ∃ k, k ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 4 * cert.length + 12 ∧
      steps machine ⟨.running machine.start,
        SymbolLists.cursor M q s bits clock (cert.map bitToSymbol ++ .mark :: later)⟩ k =
        ⟨.running (MasterCertificateFront.done (CertificateStream.front cert)),
          SymbolLists.cursor M q s bits clock ((CertificateStream.advance cert).map bitToSymbol ++ .mark :: later)⟩ :=
  run M q s bits cert clock q.val later

theorem run_equiv (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString)
    (clock index : Nat) (later : List Symbol) (input : Tape)
    (hp : Tape.TapeEquiv input (cursor M q s bits cert clock index later)) :
    ∃ k, k ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 4 * cert.length + 12 ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .running (MasterCertificateFront.done (CertificateStream.front cert)) ∧
      Tape.TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (cursor M q s bits (CertificateStream.advance cert) clock index later) := by
  obtain ⟨k, hk, ht⟩ := run M q s bits cert clock index later
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

/-- Exact count of relevant bit removals in any finite queue trace. -/
inductive Trace : BitString → Nat → BitString → Prop
  | stop (word : BitString) : Trace word 0 word
  | next {word rest : BitString} {b : Bool} {count : Nat}
      (head : CertificateStream.front word = some b)
      (tail : Trace (CertificateStream.advance word) count rest) : Trace word (count + 1) rest

theorem Trace.invariant (h : Trace word count rest) :
    rest.length = word.length ∧ CertificateStream.work rest + count = CertificateStream.work word := by
  induction h with
  | stop word => exact ⟨rfl, Nat.add_zero _⟩
  | next head tail ih =>
    have hp := CertificateStream.front_progress _ _ head
    rw [CertificateStream.advance_length] at ih
    exact ⟨ih.1, by omega⟩

theorem Trace.count_bound (h : Trace word count rest) : count ≤ word.length := by
  have hi := h.invariant
  have hw := CertificateStream.work_le_length word
  omega

/-- Charge each relevant access and one final end check. This is the
certificate-access budget, before adding register loading or tape actions. -/
theorem Trace.access_bound (h : Trace word count rest) (length : Nat) :
    (count + 1) * (2 * length + 4 * word.length + 12) ≤
      (word.length + 1) * (2 * length + 4 * word.length + 12) :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right h.count_bound 1)

theorem short_access_bound (length certLength : Nat) (hc : certLength ≤ length * length + length) :
    (certLength + 1) * (2 * length + 4 * certLength + 12) ≤
      6 * (length + 5) * (length + 5) * (length + 5) * (length + 5) := by
  have h1 : certLength + 1 ≤ (length + 5) * (length + 5) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have h2 : 2 * length + 4 * certLength + 12 ≤ 6 * (length + 5) * (length + 5) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
  have hm := Nat.mul_le_mul h1 h2
  simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hm

end PNP.Complexity.CertificateAccess
