import PNP.Complexity.CertificateStream
import PNP.TM.SegmentScan
import PNP.TM.Subroutine

/-! Read a relevant certificate bit and remove it without changing the
marked field's length. Ones fill the vacated cell. An all-ones field is
reported as end, so padding is never mistaken for another pending choice. -/

namespace PNP.TM.CertificateQueue

open PNP.Strings PNP.Complexity SegmentScan

def tape (word : BitString) (older later : List Symbol) : Tape :=
  fromRight (.mark :: older) (word.map bitToSymbol ++ .mark :: later)

def carry (saved : Bool) : Fin 3 := if saved then 1 else 2

def shifted : BitString → Bool → BitString
  | [], _ => []
  | b :: rest, saved => shifted rest b ++ [saved]

def shift : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero => ⟨.running 2, .one, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 2, .zero => ⟨.running 2, .zero, .left⟩
    | 2, .one => ⟨.running 1, .zero, .left⟩
    | 1, .mark | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem carry_run (word : BitString) (saved : Bool) (older later : List Symbol) :
    steps shift ⟨.running (carry saved), fromLeft (word.map bitToSymbol ++ .mark :: older) later⟩
      (word.length + 1) =
      ⟨.halted .accept, fromRight (.mark :: older) ((shifted word saved).map bitToSymbol ++ later)⟩ := by
  induction word generalizing saved later with
  | nil => exact step_right shift (carry saved) .mark .mark (.halted .accept) older later (by cases saved <;> rfl)
  | cons b word ih =>
    have h0 := step_fromLeft shift (carry saved) (bitToSymbol b) (bitToSymbol saved) (.running (carry b))
      (word.map bitToSymbol ++ .mark :: older) later (by cases b <;> cases saved <;> rfl)
    have ht := chain (i := 1) h0 (ih b (bitToSymbol saved :: later))
    simpa [shifted, List.append_assoc, show 1 + (word.length + 1) = (b :: word).length + 1 by simp; omega] using ht

theorem shifted_snoc (word : BitString) (b saved : Bool) :
    shifted (word ++ [b]) saved = word.reverse ++ [saved] := by
  induction word generalizing saved with
  | nil => rfl
  | cons a word ih => simp [shifted, ih, List.append_assoc]

theorem shifted_reverse (word : BitString) : shifted word.reverse true = CertificateStream.padTail word := by
  cases word with
  | nil => rfl
  | cons b word => simp [List.reverse_cons, shifted_snoc, CertificateStream.padTail]

theorem shift_run (word : BitString) (older later : List Symbol) :
    steps shift ⟨.running shift.start, tape word older later⟩ (2 * word.length + 2) =
      ⟨.halted .accept, tape (CertificateStream.padTail word) older later⟩ := by
  have h0 := scan_right shift 0 id (word.map bitToSymbol) (.mark :: older) (.mark :: later) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h0
  have h1 := step_left shift 0 .mark .mark (.running 1) ((word.map bitToSymbol).reverse ++ .mark :: older) later rfl
  have h2 := carry_run word.reverse true older (.mark :: later)
  simp only [List.map_reverse, List.length_reverse, shifted_reverse] at h2
  simpa only [tape, show word.length + 1 + (word.length + 1) = 2 * word.length + 2 by omega] using
    chain (chain h0 (j := 1) h1) h2

/-- Acceptance means a zero terminator exists, rejection means an ignored
all-ones suffix. Both prepared exits restore the exact starting tape. -/
def probe : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 0, .one, .right⟩
    | 0, .zero => ⟨.running 1, .zero, .left⟩
    | 0, .mark => ⟨.running 2, .mark, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | 2, .mark => ⟨.halted .reject, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem probe_prefix (count : Nat) (found : Bool) (older later : List Symbol) :
    steps probe ⟨.running 0, fromRight (.mark :: older)
      (List.replicate count .one ++ (if found then .zero else .mark) :: later)⟩ (2 * count + 2) =
      ⟨.halted (if found then .accept else .reject), fromRight (.mark :: older)
        (List.replicate count .one ++ (if found then .zero else .mark) :: later)⟩ := by
  let q : Fin 3 := if found then 1 else 2
  let s : Symbol := if found then .zero else .mark
  have h0 := scan_right probe 0 id (List.replicate count .one) (.mark :: older) (s :: later) (by
    intro t ht; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_left probe 0 s s (.running q) (List.replicate count .one ++ .mark :: older) later (by cases found <;> rfl)
  have h2 := scan_left probe q id (List.replicate count .one) (.mark :: older) (s :: later) (by
    intro t ht; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht; cases found <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h2
  have h3 := step_right probe q .mark .mark (.halted (if found then .accept else .reject)) older
    (List.replicate count .one ++ s :: later) (by cases found <;> rfl)
  simpa only [show count + 1 + count + 1 = 2 * count + 2 by omega] using
    chain (chain (chain h0 (j := 1) h1) h2) (j := 1) h3

theorem probe_run (word : BitString) (older later : List Symbol) :
    ∃ k, k ≤ 2 * word.length + 2 ∧ steps probe ⟨.running probe.start, tape word older later⟩ k =
      ⟨.halted (if (PrefixCode.parseNat word).isSome then .accept else .reject), tape word older later⟩ := by
  cases hp : PrefixCode.parseNat word with
  | none =>
    have he := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff word).mp hp)
    simp only [List.map_replicate, bitToSymbol] at he
    exact ⟨2 * word.length + 2, Nat.le_refl _, by simpa [tape, hp, he] using probe_prefix word.length false older later⟩
  | some pair =>
    obtain ⟨i, rest⟩ := pair
    have he := PrefixCode.parseNat_reconstruct word i rest hp
    have hl := congrArg List.length he
    simp only [List.length_append, PrefixCode.encodeNat_length] at hl
    have ht := probe_prefix i true older (rest.map bitToSymbol ++ .mark :: later)
    have hw : (PrefixCode.encodeNat i ++ rest).map bitToSymbol = word.map bitToSymbol := congrArg (List.map bitToSymbol) he
    refine ⟨2 * i + 2, by omega, ?_⟩
    simpa only [tape, hp, Option.isSome_some, ↓reduceIte, List.map_append, PrefixCode.encodeNat,
      List.map_replicate, List.map_cons, List.map_nil, bitToSymbol, List.cons_append, List.nil_append,
      List.append_assoc, ← hw] using ht

def probeEmbed (q : Fin 3) : Fin 13 := ⟨q.val, by omega⟩
def shiftEmbed (b : Bool) (q : Fin 3) : Fin 13 := ⟨4 + (if b then 3 else 0) + q.val, by split <;> omega⟩
def done : Option Bool → Fin 13
  | some false => 10 | some true => 11 | none => 12

def probeResume : HaltState → MachineState 13
  | .accept => .running 3 | .reject => .running (done none)
def shiftResume (b : Bool) : HaltState → MachineState 13
  | .accept => .running (done (some b)) | .reject => .halted .reject

def machine : TM 13 where
  start := probeEmbed probe.start
  transition := fun q s =>
    if h : q.val < 3 then
      let tr := probe.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState probeEmbed probeResume tr.nextState, tr.write, tr.move⟩
    else if q.val = 3 then match s with
      | .zero => ⟨.running (shiftEmbed false shift.start), s, .stay⟩
      | .one => ⟨.running (shiftEmbed true shift.start), s, .stay⟩
      | _ => ⟨.halted .reject, s, .stay⟩
    else if h' : q.val < 10 then
      let b := decide (7 ≤ q.val)
      let tr := shift.transition ⟨(q.val - 4) % 3, by omega⟩ s
      ⟨Subroutine.mapState (shiftEmbed b) (shiftResume b) tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

theorem probe_transition (q : Fin 3) (s : Symbol) : machine.transition (probeEmbed q) s =
    ⟨Subroutine.mapState probeEmbed probeResume (probe.transition q s).nextState,
      (probe.transition q s).write, (probe.transition q s).move⟩ := by simp [machine, probeEmbed, q.isLt]

theorem shift_transition (b : Bool) (q : Fin 3) (s : Symbol) : machine.transition (shiftEmbed b q) s =
    ⟨Subroutine.mapState (shiftEmbed b) (shiftResume b) (shift.transition q s).nextState,
      (shift.transition q s).write, (shift.transition q s).move⟩ := by
  cases b <;> simp [machine, shiftEmbed, show ¬ 4 + q.val < 3 by omega, show ¬ 4 + q.val = 3 by omega,
    show 4 + q.val < 10 by omega, show ¬ 7 ≤ 4 + q.val by omega, show ¬ 7 + q.val < 3 by omega,
    show ¬ 7 + q.val = 3 by omega, show 7 + q.val < 10 by omega, show 7 ≤ 7 + q.val by omega,
    Nat.mod_eq_of_lt q.isLt, show (7 + q.val - 4) % 3 = q.val by omega]

theorem read_step (b : Bool) (rest : BitString) (older later : List Symbol) :
    step machine ⟨.running 3, tape (b :: rest) older later⟩ =
      ⟨.running (shiftEmbed b shift.start), tape (b :: rest) older later⟩ := by cases b <;> rfl

/-- Each exit returns to the same field anchor. End preserves the word;
a bit exit removes that bit and fills one cell at the right with one. -/
theorem run (word : BitString) (older later : List Symbol) :
    ∃ k, k ≤ 4 * word.length + 5 ∧ steps machine ⟨.running machine.start, tape word older later⟩ k =
      ⟨.running (done (CertificateStream.front word)), tape (CertificateStream.advance word) older later⟩ := by
  obtain ⟨a, ha, h0⟩ := probe_run word older later
  cases hp : PrefixCode.parseNat word with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run probe machine probeEmbed probeResume probe_transition _ _ a .reject h0
    exact ⟨k, by omega, by simpa [CertificateStream.front, CertificateStream.advance, hp, probeResume] using ht⟩
  | some pair =>
    simp only [hp, Option.isSome_some, ↓reduceIte] at h0
    obtain ⟨b, rest, hw⟩ : ∃ b rest, word = b :: rest := by cases word with
      | nil => simp [PrefixCode.parseNat] at hp
      | cons b rest => exact ⟨b, rest, rfl⟩
    subst word
    have hf : CertificateStream.front (b :: rest) = some b := by
      cases b
      · rfl
      · apply CertificateStream.front_one
        cases hr : PrefixCode.parseNat rest <;> simp_all [PrefixCode.parseNat]
    obtain ⟨i, hi, h1⟩ := Subroutine.bounded_run probe machine probeEmbed probeResume probe_transition _ _ a .accept h0
    obtain ⟨j, hj, h2⟩ := Subroutine.bounded_run shift machine (shiftEmbed b) (shiftResume b) (shift_transition b)
      _ _ _ .accept (shift_run (b :: rest) older later)
    refine ⟨i + 1 + j, by omega, ?_⟩
    simpa only [probeResume, shiftResume, CertificateStream.advance, hf, Option.isSome_some, ↓reduceIte] using
      chain (chain h1 (j := 1) (read_step b rest older later)) h2

end PNP.TM.CertificateQueue
