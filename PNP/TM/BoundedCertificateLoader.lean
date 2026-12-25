import PNP.TM.RemoteRegister
import PNP.TM.StrictChoiceGuard
import PNP.TM.MasterCertificateFront
import PNP.Complexity.CertificateIndex

/-! A bounded certificate-index loader at a counted list in a binary master.
The loop guards the exterior index, consumes a relevant certificate bit,
increments on one, and accepts at zero. A reset prelude replaces the old
simulated state by index zero. End and overflow reject this running phase. -/

namespace PNP.TM.BoundedCertificateLoader

open PNP.Strings PNP.Complexity SegmentScan Tape

def guardEmbed (q : Fin 16) : Fin 79 := ⟨q.val, by omega⟩
def frontEmbed (q : Fin 52) : Fin 79 := ⟨16 + q.val, by omega⟩
def incrementEmbed (q : Fin 11) : Fin 79 := ⟨68 + q.val, by omega⟩
def guardResume : HaltState → MachineState 79
  | .accept => .running (frontEmbed MasterCertificateFront.machine.start)
  | .reject => .halted .reject
def incrementResume : HaltState → MachineState 79
  | .accept => .running (guardEmbed StrictChoiceGuard.machine.start)
  | .reject => .halted .reject

def loop : TM 79 where
  start := guardEmbed StrictChoiceGuard.machine.start
  transition := fun q s =>
    if h : q.val < 16 then
      let tr := StrictChoiceGuard.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState guardEmbed guardResume tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 68 then
      if q.val < 65 then
        let tr := MasterCertificateFront.machine.transition ⟨q.val - 16, by omega⟩ s
        ⟨Subroutine.mapState frontEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
      else if q.val = 65 then ⟨.halted .accept, s, .stay⟩
      else if q.val = 66 then ⟨.running (incrementEmbed RemoteRegister.increment.start), s, .stay⟩
      else ⟨.halted .reject, s, .stay⟩
    else
      let tr := RemoteRegister.increment.transition ⟨q.val - 68, by omega⟩ s
      ⟨Subroutine.mapState incrementEmbed incrementResume tr.nextState, tr.write, tr.move⟩

def machine : TM 99 := seq RemoteRegister.reset loop

def cursor (before payload cert : BitString) (index count : Nat) (later : List Symbol) : Tape :=
  MasterCertificateFront.cursor (before ++ [false]) (PrefixCode.encodeNat count ++ payload)
    cert (RetainedStart.stateFrame index) later

def budget (size certLength : Nat) : Nat := 24 * (size + 1) * (size + 1) + 4 * certLength + 20

theorem guard_transition (q : Fin 16) (s : Symbol) : loop.transition (guardEmbed q) s =
    ⟨Subroutine.mapState guardEmbed guardResume (StrictChoiceGuard.machine.transition q s).nextState,
      (StrictChoiceGuard.machine.transition q s).write, (StrictChoiceGuard.machine.transition q s).move⟩ := by
  simp [loop, guardEmbed, q.isLt]

theorem increment_transition (q : Fin 11) (s : Symbol) : loop.transition (incrementEmbed q) s =
    ⟨Subroutine.mapState incrementEmbed incrementResume (RemoteRegister.increment.transition q s).nextState,
      (RemoteRegister.increment.transition q s).write, (RemoteRegister.increment.transition q s).move⟩ := by
  simp [loop, incrementEmbed, show ¬ 68 + q.val < 16 by omega, show ¬ 68 + q.val < 68 by omega]

theorem front_transition (q : Fin 52) (s : Symbol) (next : Fin 52)
    (hn : (MasterCertificateFront.machine.transition q s).nextState = .running next) :
    loop.transition (frontEmbed q) s =
      ⟨.running (frontEmbed next), (MasterCertificateFront.machine.transition q s).write,
        (MasterCertificateFront.machine.transition q s).move⟩ := by
  have hq : q.val < 49 := by
    by_cases h : q.val < 49
    · exact h
    have he : q.val = 49 ∨ q.val = 50 ∨ q.val = 51 := by omega
    rcases he with he | he | he <;> simp [MasterCertificateFront.machine, he] at hn
  simp [loop, frontEmbed, show ¬ 16 + q.val < 16 by omega, show 16 + q.val < 68 by omega,
    show 16 + q.val < 65 by omega, hn, Subroutine.mapState]

theorem dispatch (r : Option Bool) (tape : Tape) :
    step loop ⟨.running (frontEmbed (MasterCertificateFront.done r)), tape⟩ =
      ⟨(match r with
        | some false => .halted .accept
        | some true => .running (incrementEmbed RemoteRegister.increment.start)
        | none => .halted .reject), tape⟩ := by
  cases r with
  | none => cases tape <;> rfl
  | some b => cases b <;> cases tape <;> rfl

theorem cursor_guard (before payload cert : BitString) (index count : Nat) (later : List Symbol) :
    cursor before payload cert index count later = StrictChoiceGuard.input before index count []
      (payload.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) := by
  simp [cursor, MasterCertificateFront.cursor, StrictChoiceGuard.input, StrictChoiceGuard.layout,
    RemoteCounter.layout, RemoteCounter.frame, RetainedStart.stateFrame, PrefixCode.encodeNat,
    List.append_assoc, bitToSymbol]

theorem cursor_register (before payload cert : BitString) (index count : Nat) (later : List Symbol) :
    cursor before payload cert index count later = RemoteRegister.cursor (before ++ [false]) index
      (((PrefixCode.encodeNat count ++ payload).map bitToSymbol) ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) := rfl

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]

theorem guard_valid (before payload cert : BitString) (index count : Nat) (later : List Symbol)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert index count later)) (hi : index < count) :
    ∃ k, k ≤ 2 * index * index + 2 * (before.length + 1) * (index + 1) + 10 * index + 8 ∧
      (steps loop ⟨.running loop.start, input⟩ k).state = .running (frontEmbed MasterCertificateFront.machine.start) ∧
      TapeEquiv (steps loop ⟨.running loop.start, input⟩ k).tape (cursor before payload cert index count later) := by
  obtain ⟨a, ha, ht⟩ := StrictChoiceGuard.valid before index count []
    (payload.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) hi
  rw [← cursor_guard] at ht
  have he := steps_TapeEquiv StrictChoiceGuard.machine (.running StrictChoiceGuard.machine.start) hp a
  rw [ht] at he
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run StrictChoiceGuard.machine loop guardEmbed guardResume
    guard_transition _ _ a .accept (config_eq he.1)
  change steps loop ⟨.running loop.start, input⟩ k = _ at hu
  exact ⟨k, Nat.le_trans hk ha, congrArg Config.state hu, by simpa only [hu] using he.2⟩

theorem guard_invalid (before payload cert : BitString) (index count : Nat) (later : List Symbol)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert index count later)) (hi : count ≤ index) :
    ∃ k, k ≤ 2 * count * count + 2 * (before.length + 1) * count + 5 * count + 1 ∧
      (steps loop ⟨.running loop.start, input⟩ k).state = .halted .reject := by
  obtain ⟨a, ha, ht⟩ := StrictChoiceGuard.invalid before count (index - count) []
    (payload.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))
  rw [Nat.add_sub_of_le hi, ← cursor_guard] at ht
  have he := steps_TapeEquiv StrictChoiceGuard.machine (.running StrictChoiceGuard.machine.start) hp a
  rw [ht] at he
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run StrictChoiceGuard.machine loop guardEmbed guardResume
    guard_transition _ _ a .reject (config_eq he.1)
  exact ⟨k, Nat.le_trans hk ha, congrArg Config.state hu⟩

theorem front_run (before payload cert : BitString) (index count : Nat) (later : List Symbol)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert index count later)) :
    ∃ k, k ≤ 2 * (count + payload.length) + 4 * cert.length + 12 ∧
      (steps loop ⟨.running (frontEmbed MasterCertificateFront.machine.start), input⟩ k).state =
        .running (frontEmbed (MasterCertificateFront.done (CertificateStream.front cert))) ∧
      TapeEquiv (steps loop ⟨.running (frontEmbed MasterCertificateFront.machine.start), input⟩ k).tape
        (cursor before payload (CertificateStream.advance cert) index count later) := by
  obtain ⟨b, rest, hr⟩ : ∃ b rest, PrefixCode.encodeNat count ++ payload = b :: rest := by
    cases count with
    | zero => exact ⟨false, payload, rfl⟩
    | succ count => exact ⟨true, PrefixCode.encodeNat count ++ payload, rfl⟩
  have hl := congrArg List.length hr
  simp only [List.length_append, PrefixCode.encodeNat_length, List.length_cons] at hl
  obtain ⟨k, hk, ht⟩ := MasterCertificateFront.run (before ++ [false]) rest cert b
    (RetainedStart.stateFrame index) later
  have hm := Subroutine.steps_running MasterCertificateFront.machine loop frontEmbed front_transition _ k
    (MasterCertificateFront.done (CertificateStream.front cert)) (congrArg Config.state ht)
  rw [ht] at hm
  have ht' : steps loop ⟨.running (frontEmbed MasterCertificateFront.machine.start), cursor before payload cert index count later⟩ k =
      ⟨.running (frontEmbed (MasterCertificateFront.done (CertificateStream.front cert))),
        cursor before payload (CertificateStream.advance cert) index count later⟩ := by
    simpa only [cursor, hr, Subroutine.mapConfig, Subroutine.mapState] using hm
  have he := steps_TapeEquiv loop (.running (frontEmbed MasterCertificateFront.machine.start)) hp k
  rw [ht'] at he
  exact ⟨k, by omega, he⟩

theorem increment_run (before payload cert : BitString) (index count : Nat) (later : List Symbol)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert index count later)) :
    ∃ k, k ≤ 2 * (before.length + 1) + 2 * index + 7 ∧
      (steps loop ⟨.running (incrementEmbed RemoteRegister.increment.start), input⟩ k).state = .running loop.start ∧
      TapeEquiv (steps loop ⟨.running (incrementEmbed RemoteRegister.increment.start), input⟩ k).tape
        (cursor before payload cert (index + 1) count later) := by
  obtain ⟨b, rest, hr⟩ : ∃ b rest, PrefixCode.encodeNat count ++ payload = b :: rest := by
    cases count with
    | zero => exact ⟨false, payload, rfl⟩
    | succ count => exact ⟨true, PrefixCode.encodeNat count ++ payload, rfl⟩
  rw [cursor_register, hr] at hp
  have he := RemoteRegister.increment_equiv (before ++ [false]) index b
    (rest.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) input hp
  obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run RemoteRegister.increment loop incrementEmbed incrementResume
    increment_transition _ _ _ .accept (config_eq he.1)
  refine ⟨k, by simpa using hk, congrArg Config.state ht, ?_⟩
  rw [ht, cursor_register, hr]
  exact he.2

theorem round_cost (before payload : BitString) (certLength index count size : Nat)
    (hsize : before.length + 1 + (count + 1) + payload.length ≤ size) (hi : index ≤ count) :
    (2 * index * index + 2 * (before.length + 1) * (index + 1) + 10 * index + 8) +
      (2 * (count + payload.length) + 4 * certLength + 12) +
      (2 * (before.length + 1) + 2 * index + 7) + 1 ≤ budget size certLength := by
  have hs : index ≤ size := by omega
  have hb : before.length + 1 ≤ size := by omega
  have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hs
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) (Nat.add_le_add_right hs 1)
  simp only [budget, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hsq hp ⊢
  omega

/-- One guarded access either stops or returns to the guard with an
incremented index. A rejected overflow need not restore its spent cells. -/
theorem round_run (before payload cert : BitString) (index count size : Nat) (later : List Symbol)
    (hsize : before.length + 1 + (count + 1) + payload.length ≤ size)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert index count later)) :
    ∃ k, k ≤ budget size cert.length ∧
      if index < count then
        match CertificateStream.front cert with
        | none => (steps loop ⟨.running loop.start, input⟩ k).state = .halted .reject
        | some false => (steps loop ⟨.running loop.start, input⟩ k).state = .halted .accept ∧
            TapeEquiv (steps loop ⟨.running loop.start, input⟩ k).tape
              (cursor before payload (CertificateStream.advance cert) index count later)
        | some true => (steps loop ⟨.running loop.start, input⟩ k).state = .running loop.start ∧
            TapeEquiv (steps loop ⟨.running loop.start, input⟩ k).tape
              (cursor before payload (CertificateStream.advance cert) (index + 1) count later)
      else (steps loop ⟨.running loop.start, input⟩ k).state = .halted .reject := by
  by_cases hi : index < count
  · obtain ⟨a, ha, hga, hgt⟩ := guard_valid before payload cert index count later input hp hi
    obtain ⟨b, hb, hfa, hft⟩ := front_run before payload cert index count later
      (steps loop ⟨.running loop.start, input⟩ a).tape hgt
    have hgf : steps loop ⟨.running loop.start, input⟩ (a + b) =
        steps loop ⟨.running (frontEmbed MasterCertificateFront.machine.start),
          (steps loop ⟨.running loop.start, input⟩ a).tape⟩ b := by rw [steps_add, config_eq hga]
    rw [← hgf] at hfa hft
    have hd : steps loop ⟨.running loop.start, input⟩ (a + b + 1) =
        ⟨(match CertificateStream.front cert with
          | none => .halted .reject
          | some false => .halted .accept
          | some true => .running (incrementEmbed RemoteRegister.increment.start)),
          (steps loop ⟨.running loop.start, input⟩ (a + b)).tape⟩ := by
      rw [steps_add, config_eq hfa]
      cases CertificateStream.front cert with
      | none => exact dispatch none _
      | some bit => cases bit <;> exact dispatch _ _
    have hc := round_cost before payload cert.length index count size hsize (Nat.le_of_lt hi)
    cases hf : CertificateStream.front cert with
    | none => exact ⟨a + b + 1, by omega, by simp only [hi, ↓reduceIte, hf, hd]⟩
    | some bit =>
      cases bit
      · exact ⟨a + b + 1, by omega, by simpa only [hi, ↓reduceIte, hf, hd, true_and] using hft⟩
      · obtain ⟨j, hj, hia, hit⟩ := increment_run before payload (CertificateStream.advance cert) index count later
          (steps loop ⟨.running loop.start, input⟩ (a + b)).tape hft
        have ht : steps loop ⟨.running loop.start, input⟩ (a + b + 1 + j) =
            steps loop ⟨.running (incrementEmbed RemoteRegister.increment.start),
              (steps loop ⟨.running loop.start, input⟩ (a + b)).tape⟩ j := by
          rw [steps_add, hd, hf]
        exact ⟨a + b + 1 + j, by omega, by simpa only [hi, ↓reduceIte, hf, ht] using And.intro hia hit⟩
  · obtain ⟨k, hk, ht⟩ := guard_invalid before payload cert index count later input hp (by omega)
    have hc := round_cost before payload cert.length count count size hsize (Nat.le_refl _)
    simp only [Nat.mul_add] at hc hk
    exact ⟨k, by omega, by simpa only [hi, ↓reduceIte] using ht⟩

/-- The successful tape is specified only after loading; rejection may
leave the guard's temporary counter marks. -/
def Result (before payload : BitString) (count : Nat) (later : List Symbol)
    (answer : Option (Nat × BitString)) (output : Config states) : Prop :=
  match answer with
  | none => output.state = .halted .reject
  | some (index, rest) => output.state = .halted .accept ∧
      TapeEquiv output.tape (cursor before payload rest index count later)

theorem Result.halts (h : Result before payload count later answer output) :
    output.state = .halted (if answer.isSome then .accept else .reject) := by
  cases answer with
  | none => exact h
  | some pair => exact h.1

/-- The finite control never receives the bound or pending index as an
argument. The decreasing distance to the on-tape count bounds its loop. -/
theorem loop_run (before payload cert : BitString) (index count size : Nat) (later : List Symbol)
    (hsize : before.length + 1 + (count + 1) + payload.length ≤ size)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert index count later)) :
    ∃ k, k ≤ (count - index + 1) * budget size cert.length ∧
      Result before payload count later (CertificateIndex.load count index cert)
        (steps loop ⟨.running loop.start, input⟩ k) := by
  generalize hd : count - index = distance
  induction distance using Nat.strongRecOn generalizing index cert input with
  | ind distance ih =>
    obtain ⟨a, ha, ht⟩ := round_run before payload cert index count size later hsize input hp
    by_cases hi : index < count
    · rw [if_pos hi] at ht
      rw [CertificateIndex.load_step _ _ _ hi]
      cases hf : CertificateStream.front cert with
      | none =>
        simp only [hf] at ht ⊢
        exact ⟨a, Nat.le_trans ha (Nat.le_mul_of_pos_left _ (by omega)), ht⟩
      | some b =>
        cases b
        · simp only [hf] at ht ⊢
          exact ⟨a, Nat.le_trans ha (Nat.le_mul_of_pos_left _ (by omega)), ht⟩
        · simp only [hf] at ht ⊢
          obtain ⟨j, hj, hu⟩ := ih (count - (index + 1)) (by omega) (CertificateStream.advance cert) (index + 1)
            (steps loop ⟨.running loop.start, input⟩ a).tape ht.2 rfl
          have hc : steps loop ⟨.running loop.start, input⟩ (a + j) =
              steps loop ⟨.running loop.start, (steps loop ⟨.running loop.start, input⟩ a).tape⟩ j := by
            rw [steps_add, config_eq ht.1]
          refine ⟨a + j, ?_, by simpa only [hc] using hu⟩
          rw [CertificateStream.advance_length] at hj
          have he : count - (index + 1) + 1 = distance := by omega
          rw [he] at hj
          rw [Nat.add_mul, Nat.one_mul]
          omega
    · rw [if_neg hi] at ht
      rw [CertificateIndex.overflow _ _ _ (by omega)]
      exact ⟨a, Nat.le_trans ha (Nat.le_mul_of_pos_left _ (by omega)), ht⟩

theorem run (before payload cert : BitString) (old count size : Nat) (later : List Symbol)
    (hsize : before.length + 1 + (count + 1) + payload.length ≤ size)
    (input : Tape) (hp : TapeEquiv input (cursor before payload cert old count later)) :
    ∃ k, k ≤ 4 * (before.length + 1) + 2 * old + 10 + (count + 1) * budget size cert.length ∧
      Result before payload count later (CertificateIndex.load count 0 cert)
        (steps machine ⟨.running machine.start, input⟩ k) := by
  obtain ⟨b, rest, hr⟩ : ∃ b rest, PrefixCode.encodeNat count ++ payload = b :: rest := by
    cases count with
    | zero => exact ⟨false, payload, rfl⟩
    | succ count => exact ⟨true, PrefixCode.encodeNat count ++ payload, rfl⟩
  have hp' := hp
  rw [cursor_register, hr] at hp'
  obtain ⟨a, ha, hs, ht⟩ := RemoteRegister.reset_equiv (before ++ [false]) old b
    (rest.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) input hp'
  have he : TapeEquiv (steps RemoteRegister.reset ⟨.running RemoteRegister.reset.start, input⟩ a).tape
      (cursor before payload cert 0 count later) := by rw [cursor_register, hr]; exact ht
  obtain ⟨j, hj, hu⟩ := loop_run before payload cert 0 count size later hsize
    (steps RemoteRegister.reset ⟨.running RemoteRegister.reset.start, input⟩ a).tape he
  obtain ⟨k, hk, hc⟩ := seq_bounded_runs RemoteRegister.reset loop _ _ _ a j
    (if (CertificateIndex.load count 0 cert).isSome then .accept else .reject) (config_eq hs) (config_eq hu.halts)
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at ha
    simp only [Nat.sub_zero] at hj
    omega
  · change steps machine ⟨.running machine.start, input⟩ k = _ at hc
    cases hl : CertificateIndex.load count 0 cert with
    | none => simp only [Result, hc, hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some pair =>
      obtain ⟨index, tail⟩ := pair
      rw [hl] at hu
      exact ⟨by simp only [hc, hl, Option.isSome_some, ↓reduceIte], by simpa only [hc] using hu.2⟩

end PNP.TM.BoundedCertificateLoader
