import PNP.Complexity.CertificateNavigation
import PNP.Complexity.MasterTransition
import PNP.TM.CertificateInstructionReturn

/-! Decode a selected master field, replace the exterior state, and carry
the instruction back to the actual replay anchor in one fixed controller.
The selected cursor and the visit's installed return address remain entry
conditions. Row/list selection and certificate loading are separate. -/

namespace PNP.Complexity.CertificateTransition

open PNP.Strings PNP.TM PNP.TM.Encoding PNP.TM.Tape

def decodeEmbed (q : Fin 73) : Fin 325 := ⟨q.val, by omega⟩
def returnEmbed (q : Fin 252) : Fin 325 := ⟨73 + q.val, by omega⟩
def decoderExit (r : Fin 12) : Fin 73 := ⟨61 + r.val, by omega⟩
def dispatch (r : Fin 12) : MachineState 325 := .running (returnEmbed (CertificateInstructionReturn.done r))

def machine : TM 325 where
  start := decodeEmbed RemoteTransition.machine.start
  transition := fun q s =>
    if h : q.val < 73 then
      if hd : q.val < 61 then
        let tr := RemoteTransition.machine.transition ⟨q.val, h⟩ s
        ⟨Subroutine.mapState decodeEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
      else
        ⟨.running (returnEmbed (CertificateInstructionReturn.entry ⟨q.val - 61, by omega⟩)), s, .stay⟩
    else
      let tr := CertificateInstructionReturn.machine.transition ⟨q.val - 73, by omega⟩ s
      ⟨Subroutine.mapState returnEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩

theorem decode_transition (q : Fin 73) (s : Symbol) (next : Fin 73)
    (hn : (RemoteTransition.machine.transition q s).nextState = .running next) :
    machine.transition (decodeEmbed q) s =
      ⟨.running (decodeEmbed next), (RemoteTransition.machine.transition q s).write,
        (RemoteTransition.machine.transition q s).move⟩ := by
  by_cases hq : q.val < 61
  · simp only [machine, decodeEmbed, q.isLt, ↓reduceDIte, hq, Fin.eta, hn, Subroutine.mapState]
  · let r : Fin 12 := ⟨q.val - 61, by omega⟩
    have he : RemoteTransition.dispatch r = .running q := by
      change MachineState.running ⟨9 + (52 + r.val), _⟩ = .running q
      congr 1
      apply Fin.ext
      simp only [r]
      omega
    have ht := congrArg Config.state (RemoteTransition.dispatch_step r ⟨[], s, []⟩)
    rw [he] at ht
    change (RemoteTransition.machine.transition q s).nextState = .halted .accept at ht
    rw [hn] at ht
    cases ht

theorem return_transition (q : Fin 252) (s : Symbol) :
    machine.transition (returnEmbed q) s =
      ⟨Subroutine.mapState returnEmbed MachineState.halted (CertificateInstructionReturn.machine.transition q s).nextState,
        (CertificateInstructionReturn.machine.transition q s).write, (CertificateInstructionReturn.machine.transition q s).move⟩ := by
  simp [machine, returnEmbed, show ¬ 73 + q.val < 73 by omega]

theorem dispatch_step (r : Fin 12) (tape : Tape) :
    step machine ⟨.running (decodeEmbed (decoderExit r)), tape⟩ =
      ⟨.running (returnEmbed (CertificateInstructionReturn.entry r)), tape⟩ := by
  have h1 : 61 + r.val < 73 := by omega
  have h2 : ¬ 61 + r.val < 61 := by omega
  have he : 61 + r.val - 61 = r.val := by omega
  simp [step, machine, decodeEmbed, decoderExit, h1, h2, he, Tape.read, Tape.write, applyMove]

/-- The target intercepts the decoder's accepting dispatch step and enters
    the return controller with the same residue. No host-language selection
    of a write/move-specific machine occurs. -/
theorem run_runtime (L : InstanceNavigation.Layout encoded) (bits cert before after : BitString)
    (spare index clock spent old : Nat) (tr : Transition n) (data : List Symbol) (input : Tape)
    (hsplit : before ++ PrefixCode.encodeNat (encodeTransition tr) ++ after = encoded)
    (hold : old ≤ encoded.length + 1) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + spent + bits.length ≤ encoded.length)
    (hp : TapeEquiv input (MasterTransition.cursor before after old tr
      (CertificateRoute.continuation spare index clock L.bound (L.gap + spent) L.used bits cert L.word data))) :
    ∃ k, k ≤ 152 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape encoded bits cert spare index clock spent
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data) := by
  let r := RemoteTransition.instruction tr.write tr.move
  let later := CertificateRoute.continuation spare index clock L.bound (L.gap + spent) L.used bits cert L.word data
  obtain ⟨i, hi, hs, he⟩ := MasterTransition.master_run encoded before after old tr later input hsplit hold hp
  let output := (steps RemoteTransition.machine ⟨.running RemoteTransition.machine.start, input⟩ i).tape
  have hr : RemoteTransition.dispatch r = .running (decoderExit r) := by
    change MachineState.running ⟨9 + (52 + r.val), _⟩ = .running (decoderExit r)
    congr 1
    apply Fin.ext
    simp only [decoderExit]
    omega
  rw [hr] at hs
  have hd : steps RemoteTransition.machine ⟨.running RemoteTransition.machine.start, input⟩ i =
      ⟨.running (decoderExit r), output⟩ := by rw [← hs]
  have h0 := Subroutine.steps_running RemoteTransition.machine machine decodeEmbed decode_transition
    ⟨.running RemoteTransition.machine.start, input⟩ i (decoderExit r) hs
  rw [hd] at h0
  change steps machine ⟨.running machine.start, input⟩ i =
    ⟨.running (decodeEmbed (decoderExit r)), output⟩ at h0
  obtain ⟨j, hj, ht, hu⟩ := CertificateInstructionReturn.run_equiv r spare index clock L.bound (L.gap + spent) L.used bits encoded cert
    L.word (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data L.bound_five L.safe output he
  have h1 := Subroutine.steps_running CertificateInstructionReturn.machine machine returnEmbed (by
    intro q s next hn
    rw [return_transition, hn]
    rfl) ⟨.running (CertificateInstructionReturn.entry r), output⟩ j (CertificateInstructionReturn.done r) ht
  have h2 : steps machine ⟨.running machine.start, input⟩ (i + 1 + j) =
      Subroutine.mapConfig returnEmbed MachineState.halted
        (steps CertificateInstructionReturn.machine ⟨.running (CertificateInstructionReturn.entry r), output⟩ j) := by
    rw [steps_add, steps_add, h0]
    change steps machine (step machine ⟨.running (decodeEmbed (decoderExit r)), output⟩) j = _
    rw [dispatch_step]
    exact h1
  have hb := CertificateNavigation.route_bound_runtime L bits cert spare index clock spent hc hl
  have hlen : encoded.length + 3 ≤ encoded.length + 5 := by omega
  have hbudget := Nat.mul_le_mul (Nat.mul_le_mul_left 80 hlen) hlen
  have hpos : 1 ≤ (encoded.length + 5) * (encoded.length + 5) := Nat.mul_pos (by omega) (by omega)
  refine ⟨i + 1 + j, ?_, ?_, ?_⟩
  · simp only [Nat.mul_assoc] at hi hbudget hb hpos ⊢
    omega
  · rw [h2]
    simp only [Subroutine.mapConfig, ht, Subroutine.mapState, dispatch, r]
  · rw [h2]
    rw [CertificateNavigation.runtime_input_eq] at hu
    exact hu

theorem run (L : InstanceNavigation.Layout encoded) (bits cert before after : BitString)
    (spare index clock old : Nat) (tr : Transition n) (data : List Symbol) (input : Tape)
    (hsplit : before ++ PrefixCode.encodeNat (encodeTransition tr) ++ after = encoded)
    (hold : old ≤ encoded.length + 1) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + bits.length ≤ encoded.length)
    (hp : TapeEquiv input (MasterTransition.cursor before after old tr
      (CertificateRoute.continuation spare index clock L.bound L.gap L.used bits cert L.word data))) :
    ∃ k, k ≤ 152 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.registerTape encoded bits cert spare index clock
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data) := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    run_runtime L bits cert before after spare index clock 0 old tr data input hsplit hold hc hl hp

end PNP.Complexity.CertificateTransition
