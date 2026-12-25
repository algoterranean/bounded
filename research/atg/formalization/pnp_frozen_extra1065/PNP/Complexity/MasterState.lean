import PNP.TM.StoredStateClassify
import PNP.Complexity.MasterRows

/-! The physical stored-state classifier on a canonical retained master,
including both encoded halt states and reuse after exterior-state shrinkage. -/

namespace PNP.Complexity.MasterState

open PNP.Strings PNP.TM Encoding SegmentScan Tape UniversalBoundedNP StoredStateClassify

def classification : MachineState n → Class
  | .running _ => .running
  | .halted .accept => .accepting
  | .halted .reject => .rejecting

theorem encoded_run (state : MachineState n) (older rest : List Symbol) :
    ∃ k, k ≤ 16 * (n + 1) * (n + 1) ∧
      steps machine ⟨.running machine.start, input n (encodeMachineState state) older rest⟩ k =
        ⟨.running (done (classification state)), input n (encodeMachineState state) older rest⟩ := by
  cases state with
  | running q =>
    obtain ⟨k, hk, ht⟩ := running n q.val older rest q.isLt
    have hq : q.val ≤ n := by omega
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq) hq
    refine ⟨k, ?_, ht⟩
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hk hb ⊢
    omega
  | halted h =>
    cases h with
    | accept =>
      obtain ⟨k, hk, ht⟩ := accepting n older rest
      refine ⟨k, ?_, ht⟩
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hk ⊢
      omega
    | reject =>
      obtain ⟨k, hk, ht⟩ := rejecting n older rest
      refine ⟨k, ?_, ht⟩
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hk ⊢
      omega

def afterHeader (M : EffNTM n) (bits : BitString) (clock : Nat) : BitString :=
  PrefixCode.encodeNat M.start.val ++ (rowCode n).list.encode (List.ofFn (rowOf M)) ++
    (PrefixCode.bits.prod PrefixCode.nat).encode (bits, clock)

theorem split (M : EffNTM n) (bits : BitString) (clock : Nat) :
    instanceCode.encode (⟨n, M⟩, bits, clock) = PrefixCode.encodeNat n ++ afterHeader M bits clock := by
  change encodeMachine ⟨n, M⟩ ++ _ = _
  simp [encodeMachine, afterHeader, List.append_assoc]

theorem master_input (M : EffNTM n) (bits : BitString) (clock code : Nat) (later : List Symbol) :
    MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) code later =
      input n code [] ((afterHeader M bits clock).map bitToSymbol ++ .mark :: later) := by
  rw [split]
  simp [MasterTransition.masterTape, input, layout, RemoteCounter.layout, RemoteCounter.frame,
    RetainedStart.stateFrame, PrefixCode.encodeNat, bitToSymbol, List.append_assoc]

theorem run (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock : Nat) (later : List Symbol) :
    ∃ k, k ≤ 16 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      steps machine ⟨.running machine.start,
        MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later⟩ k =
        ⟨.running (done (classification state)),
          MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later⟩ := by
  obtain ⟨k, hk, ht⟩ := encoded_run state [] ((afterHeader M bits clock).map bitToSymbol ++ .mark :: later)
  have hn : n + 1 ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1 := by
    rw [split, List.length_append, PrefixCode.encodeNat_length]; omega
  refine ⟨k, Nat.le_trans hk (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hn) hn), ?_⟩
  simpa only [master_input] using ht

theorem run_equiv (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock : Nat)
    (later : List Symbol) (tape : Tape)
    (hp : TapeEquiv tape (MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later)) :
    ∃ k, k ≤ 16 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      (steps machine ⟨.running machine.start, tape⟩ k).state = .running (done (classification state)) ∧
      TapeEquiv (steps machine ⟨.running machine.start, tape⟩ k).tape tape := by
  obtain ⟨k, hk, ht⟩ := run M state bits clock later
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he.1, he.2.trans hp.symm⟩

end PNP.Complexity.MasterState
