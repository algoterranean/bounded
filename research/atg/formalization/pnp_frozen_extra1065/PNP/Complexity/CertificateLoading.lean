import PNP.Complexity.CertificateAccess
import PNP.Complexity.CertificateChoice
import PNP.TM.BoundedCertificateLoader

/-! Load the actual next certificate index at the observed canonical list.
The old simulated state is reset on tape; the returned index selects the
actual list element. A further composition decodes that transition, replaces
the register with its next state, and returns the pending tape instruction.
The replay clock check/decrement and tape action remain separate operations. -/

namespace PNP.Complexity.CertificateLoading

open PNP.Strings PNP.TM Encoding Tape UniversalBoundedNP

def machine : TM 99 := BoundedCertificateLoader.machine
def choiceMachine : TM 455 := seq machine CertificateChoice.machine
def dispatch (r : Fin 12) : MachineState 455 := liftStateRight 99 (CertificateChoice.dispatch r)

def payload (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat) : BitString :=
  PrefixCode.encodeItems (transitionCode n) (M.choices q s) ++ SymbolLists.masterAfter M q s bits clock

def time (size certLength : Nat) : Nat :=
  6 * size + 10 + (size + 1) * BoundedCertificateLoader.budget size certLength

def Result (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString) (clock : Nat) (later : List Symbol)
    (answer : Option (Nat × BitString)) (output : Config states) : Prop :=
  match answer with
  | none => output.state = .halted .reject
  | some (index, rest) => output.state = .halted .accept ∧
      TapeEquiv output.tape (CertificateAccess.cursor M q s bits rest clock index later)

theorem cursor_eq (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert before : BitString)
    (clock index : Nat) (later : List Symbol) (hb : SymbolLists.masterBefore M q s = before ++ [false]) :
    CertificateAccess.cursor M q s bits cert clock index later =
      BoundedCertificateLoader.cursor before (payload M q s bits clock) cert index (M.choices q s).length later := by
  rw [CertificateAccess.cursor_eq]
  simp only [BoundedCertificateLoader.cursor, payload, hb, PrefixCode.list, List.append_assoc]

theorem run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString) (clock : Nat)
    (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (SymbolLists.cursor M q s bits clock (cert.map bitToSymbol ++ .mark :: later))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      Result M q s bits clock later (CertificateIndex.load (M.choices q s).length 0 cert)
        (steps machine ⟨.running machine.start, input⟩ k) := by
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  obtain ⟨before, hb⟩ := GuardedChoice.masterBefore_ends M q s
  have hl := congrArg List.length (SymbolLists.master_split M q s bits clock)
  rw [hb] at hl
  have hsize : before.length + 1 + ((M.choices q s).length + 1) + (payload M q s bits clock).length ≤ N := by
    simpa only [List.length_append, List.length_cons, List.length_nil, PrefixCode.list,
      PrefixCode.encodeNat_length, payload, Nat.add_assoc, Nat.zero_add] using Nat.le_of_eq hl
  have hq : q.val ≤ N := by
    have h := congrArg List.length (MasterState.split M bits clock)
    simp only [List.length_append, PrefixCode.encodeNat_length] at h
    have := q.isLt
    dsimp only [N]; omega
  change TapeEquiv input (CertificateAccess.cursor M q s bits cert clock q.val later) at hp
  rw [cursor_eq M q s bits cert before clock q.val later hb] at hp
  obtain ⟨k, hk, ht⟩ := BoundedCertificateLoader.run before (payload M q s bits clock) cert q.val
    (M.choices q s).length N later hsize input hp
  refine ⟨k, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_right (BoundedCertificateLoader.budget N cert.length)
      (show (M.choices q s).length + 1 ≤ N + 1 by omega)
    change k ≤ time N cert.length
    unfold time; omega
  · cases h : CertificateIndex.load (M.choices q s).length 0 cert with
    | none => rw [h] at ht; exact ht
    | some pair =>
      obtain ⟨index, rest⟩ := pair
      rw [h] at ht
      exact ⟨ht.1, by rw [cursor_eq M q s bits rest before clock index later hb]; exact ht.2⟩

theorem success (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert rest : BitString) (clock index : Nat)
    (later : List Symbol) (input : Tape) (hparse : PrefixCode.parseNat cert = some (index, rest))
    (hi : index < (M.choices q s).length)
    (hp : TapeEquiv input (SymbolLists.cursor M q s bits clock (cert.map bitToSymbol ++ .mark :: later))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .accept ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateAccess.cursor M q s bits (rest ++ List.replicate (index + 1) true) clock index later) := by
  obtain ⟨k, hk, ht⟩ := run M q s bits cert clock later input hp
  exact ⟨k, hk, by simpa [Result, CertificateIndex.load, hparse, hi] using ht⟩

theorem reject (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString) (clock : Nat)
    (later : List Symbol) (input : Tape) (hl : CertificateIndex.load (M.choices q s).length 0 cert = none)
    (hp : TapeEquiv input (SymbolLists.cursor M q s bits clock (cert.map bitToSymbol ++ .mark :: later))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .reject := by
  obtain ⟨k, hk, ht⟩ := run M q s bits cert clock later input hp
  exact ⟨k, hk, by simpa only [Result, hl] using ht⟩

theorem short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    time size certLength ≤ 40 * (size + 5) * (size + 5) * (size + 5) := by
  have hb : BoundedCertificateLoader.budget size certLength ≤ 28 * (size + 5) * (size + 5) := by
    simp only [BoundedCertificateLoader.budget, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul (show size + 1 ≤ size + 5 by omega) hb
  have hl : 6 * size + 10 ≤ 12 * (size + 5) * (size + 5) * (size + 5) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
  unfold time
  simp only [Nat.mul_assoc] at hm hl ⊢
  rw [Nat.mul_left_comm (size + 5) 28] at hm
  omega

theorem choice_short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    time size certLength + 172 * (size + 5) * (size + 5) + certLength ≤
      80 * (size + 5) * (size + 5) * (size + 5) := by
  have h0 := short_time size certLength hc
  have h1 := CertificateChoice.short_bound size certLength hc
  have h2 : 173 * (size + 5) * (size + 5) ≤ 40 * (size + 5) * (size + 5) * (size + 5) := by
    have hh := Nat.mul_le_mul_right ((size + 5) * (size + 5)) (show 173 ≤ 40 * (size + 5) by omega)
    simpa only [Nat.mul_assoc] using hh
  simp only [Nat.mul_assoc] at h0 h1 h2 ⊢
  omega

/-- Component accounting for at most N running-state loads. Actual clock
control and composition of successive represented configurations remain. -/
theorem batch_bound (size certLength calls : Nat) (hc : certLength ≤ size * size + size) (hn : calls ≤ size) :
    calls * time size certLength ≤ 40 * (size + 5) * (size + 5) * (size + 5) * (size + 5) := by
  have hm := Nat.mul_le_mul (show calls ≤ size + 5 by omega) (short_time size certLength hc)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hm

/-- Read the certificate's actual next index, select the corresponding
transition, install its next state, and return its write/move dispatch. -/
theorem choice_run_runtime (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert rest : BitString) (clock remaining spent : Nat)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (spare position : Nat) (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (data : List Symbol) (input : Tape) (hchoices : M.choices q s = pre ++ tr :: post)
    (hparse : PrefixCode.parseNat cert = some (pre.length, rest))
    (hc : spare + position ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hp : TapeEquiv input (SymbolLists.cursor M q s bits clock
      (CertificateRoute.continuation spare position remaining L.bound (L.gap + spent) L.used bits cert L.word data))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length +
      172 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps choiceMachine ⟨.running choiceMachine.start, input⟩ k).state = dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps choiceMachine ⟨.running choiceMachine.start, input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits
          (rest ++ List.replicate (pre.length + 1) true) spare position remaining spent
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data) := by
  let later := MasterRoute.continuation spare position remaining L.bound (L.gap + spent) L.used bits L.word data
  have hi : pre.length < (M.choices q s).length := by simp [hchoices]
  obtain ⟨a, ha, hs, ht⟩ := success M q s bits cert rest clock pre.length later input hparse hi hp
  let middle := (steps machine ⟨.running machine.start, input⟩ a).tape
  have h0 : steps machine ⟨.running machine.start, input⟩ a = ⟨.halted .accept, middle⟩ := by rw [← hs]
  obtain ⟨b, hb, hu, he⟩ := CertificateChoice.run_runtime M q s bits (rest ++ List.replicate (pre.length + 1) true)
    clock remaining spent L spare position pre tr post data middle hchoices hc hl ht
  have h1 : steps CertificateChoice.machine ⟨.running CertificateChoice.machine.start, middle⟩ b =
      ⟨CertificateChoice.dispatch (RemoteTransition.instruction tr.write tr.move),
        (steps CertificateChoice.machine ⟨.running CertificateChoice.machine.start, middle⟩ b).tape⟩ := by rw [← hu]
  obtain ⟨k, hk, h2⟩ := seq_bounded_prefix machine CertificateChoice.machine _ _ _ a b _ h0 h1
  have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct cert pre.length rest hparse)
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  refine ⟨k, ?_, congrArg Config.state h2, ?_⟩
  · simp only [List.length_append, List.length_replicate] at hb; omega
  · change steps choiceMachine ⟨.running choiceMachine.start, input⟩ k = _ at h2
    rw [h2]; exact he

theorem choice_run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert rest : BitString) (clock remaining : Nat)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (spare position : Nat) (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (data : List Symbol) (input : Tape) (hchoices : M.choices q s = pre ++ tr :: post)
    (hparse : PrefixCode.parseNat cert = some (pre.length, rest))
    (hc : spare + position ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hp : TapeEquiv input (SymbolLists.cursor M q s bits clock
      (CertificateRoute.continuation spare position remaining L.bound L.gap L.used bits cert L.word data))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length +
      172 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps choiceMachine ⟨.running choiceMachine.start, input⟩ k).state = dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps choiceMachine ⟨.running choiceMachine.start, input⟩ k).tape
        (CertificateNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits
          (rest ++ List.replicate (pre.length + 1) true) spare position remaining
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data) := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    choice_run_runtime M q s bits cert rest clock remaining 0 L spare position pre tr post data input hchoices hparse hc hl hp

theorem choice_reject (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString) (clock : Nat)
    (later : List Symbol) (input : Tape) (hl : CertificateIndex.load (M.choices q s).length 0 cert = none)
    (hp : TapeEquiv input (SymbolLists.cursor M q s bits clock (cert.map bitToSymbol ++ .mark :: later))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps choiceMachine ⟨.running choiceMachine.start, input⟩ k).state = .halted .reject := by
  obtain ⟨a, ha, hs⟩ := reject M q s bits cert clock later input hl hp
  have ht : steps machine ⟨.running machine.start, input⟩ a =
      ⟨.halted .reject, (steps machine ⟨.running machine.start, input⟩ a).tape⟩ := by rw [← hs]
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject machine CertificateChoice.machine _ _ a ht
  exact ⟨k, Nat.le_trans hk ha, congrArg Config.state hu⟩

theorem dispatch_state (r : Fin 12) : CertificateLoading.dispatch r = .running ⟨223 + 21 * r.val, by omega⟩ := by
  change MachineState.running ⟨99 + (31 + (73 + (21 * r.val + 20))), _⟩ = _
  congr 1
  apply Fin.ext
  simp only
  omega

theorem dispatch_step (r : Fin 12) (tape : Tape) : step CertificateLoading.choiceMachine ⟨CertificateLoading.dispatch r, tape⟩ =
    ⟨.halted .accept, tape⟩ := by
  have h0 := steps_seq_right_match GuardedChoice.machine CertificateTransition.machine
    ⟨CertificateTransition.dispatch r, tape⟩ 1
  have h1 := steps_seq_right_match CertificateLoading.machine CertificateChoice.machine
    ⟨CertificateChoice.dispatch r, tape⟩ 1
  have h2 := Subroutine.step_running CertificateInstructionReturn.machine CertificateTransition.machine
    CertificateTransition.returnEmbed MachineState.halted CertificateTransition.return_transition
    (CertificateInstructionReturn.done r) tape
  simp only [CertificateInstructionReturn.done_step, Subroutine.mapConfig, Subroutine.mapState] at h2
  change step CertificateTransition.machine ⟨CertificateTransition.dispatch r, tape⟩ = ⟨.halted .accept, tape⟩ at h2
  have hc : step CertificateChoice.machine ⟨CertificateChoice.dispatch r, tape⟩ = ⟨.halted .accept, tape⟩ := by
    simpa only [steps_succ, steps_zero, h2, liftStateRight] using h0
  simpa only [steps_succ, steps_zero, hc, liftStateRight] using h1

end PNP.Complexity.CertificateLoading
