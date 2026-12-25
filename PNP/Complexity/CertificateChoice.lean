import PNP.Complexity.GuardedChoice
import PNP.Complexity.CertificateTransition

/-! From a prepared certificate index at the actual list to decoded
write/move dispatch at the replay anchor. The index temporarily occupies
the exterior state register. The decoder replaces it with the next state, and
the physical return crosses the preserved certificate field.
Certificate loading and executing the pending tape action remain
separate. The immutable encoded clock and remaining replay clock are distinct. -/

namespace PNP.Complexity.CertificateChoice

open PNP.Strings PNP.TM Encoding Tape UniversalBoundedNP

def machine : TM 356 := seq GuardedChoice.machine CertificateTransition.machine
def dispatch (r : Fin 12) : MachineState 356 := liftStateRight 31 (CertificateTransition.dispatch r)

theorem short_bound (length certLength : Nat) (hc : certLength ≤ length * length + length) :
    172 * (length + 5) * (length + 5) + certLength ≤ 173 * (length + 5) * (length + 5) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem run_runtime (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString) (clock remaining spent : Nat)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (spare index : Nat) (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (data : List Symbol) (input : Tape) (hchoices : M.choices q s = pre ++ tr :: post)
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hp : TapeEquiv input (GuardedChoice.preparedCursor M q s bits clock pre.length
      (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data))) :
    ∃ k, k ≤ 172 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare index remaining spent
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data) := by
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  obtain ⟨a, ha, hs, he⟩ := GuardedChoice.master_run_equiv M q s bits clock pre tr post _ hchoices input hp
  let middle := (steps GuardedChoice.machine ⟨.running GuardedChoice.machine.start, input⟩ a).tape
  have h0 : steps GuardedChoice.machine ⟨.running GuardedChoice.machine.start, input⟩ a =
      ⟨.halted .accept, middle⟩ := by rw [← hs]
  have hold : pre.length ≤ N + 1 := by
    have ht := congrArg List.length (SymbolLists.master_split M q s bits clock)
    simp only [List.length_append, PrefixCode.list, PrefixCode.encodeNat_length, hchoices,
      List.length_cons] at ht
    dsimp only [N]; omega
  obtain ⟨b, hb, ht, hu⟩ := CertificateTransition.run_runtime L bits cert (GuardedChoice.fieldBefore M q s pre)
    (GuardedChoice.fieldAfter M q s bits clock post) spare index remaining spent pre.length tr data middle
    (GuardedChoice.field_split M q s bits clock pre tr post hchoices) hold hc hl he
  let output := (steps CertificateTransition.machine ⟨.running CertificateTransition.machine.start, middle⟩ b).tape
  have h1 : steps CertificateTransition.machine ⟨.running CertificateTransition.machine.start, middle⟩ b =
      ⟨CertificateTransition.dispatch (RemoteTransition.instruction tr.write tr.move), output⟩ := by rw [← ht]
  obtain ⟨k, hk, h2⟩ := seq_bounded_prefix GuardedChoice.machine CertificateTransition.machine _ _ _ a b _ h0 h1
  refine ⟨k, ?_, ?_, ?_⟩
  · have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 20 (show N + 1 ≤ N + 5 by omega)) (show N + 1 ≤ N + 5 by omega)
    change a ≤ 20 * (N + 1) * (N + 1) at ha
    change b ≤ 152 * (N + 5) * (N + 5) + cert.length at hb
    change k ≤ 172 * (N + 5) * (N + 5) + cert.length
    simp only [Nat.mul_assoc] at ha hb hm ⊢
    omega
  · exact congrArg Config.state h2
  · rw [show steps machine ⟨.running machine.start, input⟩ k = _ from h2]
    exact hu

theorem run (M : EffNTM n) (q : Fin n) (s : Symbol) (bits cert : BitString) (clock remaining : Nat)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (spare index : Nat) (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (data : List Symbol) (input : Tape) (hchoices : M.choices q s = pre ++ tr :: post)
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hp : TapeEquiv input (GuardedChoice.preparedCursor M q s bits clock pre.length
      (CertificateRoute.continuation spare index remaining L.bound L.gap L.used bits cert L.word data))) :
    ∃ k, k ≤ 172 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = dispatch (RemoteTransition.instruction tr.write tr.move) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare index remaining
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) data) := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    run_runtime M q s bits cert clock remaining 0 L spare index pre tr post data input hchoices hc hl hp

/-- The composition does not enter the decoder for any out-of-range index,
including zero in an empty choice list. -/
theorem reject (M : EffNTM n) (q : Fin n) (s : Symbol) (bits : BitString)
    (clock excess : Nat) (later : List Symbol) :
    ∃ k, k ≤ 20 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      (steps machine ⟨.running machine.start,
        GuardedChoice.preparedCursor M q s bits clock ((M.choices q s).length + excess) later⟩ k).state = .halted .reject := by
  obtain ⟨a, ha, hs⟩ := GuardedChoice.master_reject M q s bits clock excess later
  let output := (steps GuardedChoice.machine ⟨.running GuardedChoice.machine.start,
    GuardedChoice.preparedCursor M q s bits clock ((M.choices q s).length + excess) later⟩ a).tape
  have ht : steps GuardedChoice.machine ⟨.running GuardedChoice.machine.start,
      GuardedChoice.preparedCursor M q s bits clock ((M.choices q s).length + excess) later⟩ a =
      ⟨.halted .reject, output⟩ := by rw [← hs]
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject GuardedChoice.machine CertificateTransition.machine _ _ a ht
  exact ⟨k, Nat.le_trans hk ha, congrArg Config.state hu⟩

end PNP.Complexity.CertificateChoice
