import PNP.TM.AcceptingCertificate
import PNP.Complexity.CertificateLists

/-! The halt dispatch reached at the canonical master gets a concrete
continuation. Reject halts immediately; accept checks the remaining suffix
against the physical clock. The immutable encoded clock is independent. -/
namespace PNP.Complexity.HaltControl
open PNP.Strings PNP.TM TM.Tape UniversalBoundedNP

def acceptMachine : TM 89 := seq CertificateRoute.next AcceptingCertificate.machine
def embed (q : Fin 89) : Fin 90 := ⟨q.val, by omega⟩
def entry : HaltState → Fin 90 | .accept => embed acceptMachine.start | .reject => 89

def machine : TM 90 where
  start := entry .accept
  transition := fun q s =>
    if h : q.val < 89 then
      let tr := acceptMachine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

def time (size certLength : Nat) : Nat := size + 1 + (certLength + 1) * (500 * (size + 5) * (size + 5) + 6 * certLength)

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]

theorem accept_run (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ master.length + 1 + (CertificateStream.work cert + 1) *
        AcceptingCertificate.budget spare index clock bound gap used bits cert.length word ∧
      (steps acceptMachine ⟨.running acceptMachine.start,
        CertificateRoute.masterTape spare index clock bound gap used bits master cert word state data⟩ k).state =
          .halted (if HaltedCertificate.zeros cert ≤ clock then .accept else .reject) := by
  have h0 := CertificateRoute.next_exact master cert state (MasterRoute.continuation spare index clock bound gap used bits word data)
  obtain ⟨a, ha, ht, _⟩ := AcceptingCertificate.run spare index clock bound gap used bits master cert word state data hb hw
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs CertificateRoute.next AcceptingCertificate.machine _ _ _ (master.length + 1) a _ h0 (config_eq ht)
  exact ⟨k, by omega, congrArg Config.state hu⟩

theorem transition (q : Fin 89) (s : Symbol) : machine.transition (embed q) s =
    ⟨Subroutine.mapState embed MachineState.halted (acceptMachine.transition q s).nextState,
      (acceptMachine.transition q s).write, (acceptMachine.transition q s).move⟩ := by simp [machine, embed, q.isLt]

theorem run (result : HaltState) (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) (input : Tape)
    (hp : TapeEquiv input (CertificateRoute.masterTape spare index clock bound gap used bits master cert word state data)) :
    ∃ k, k ≤ master.length + 1 + (CertificateStream.work cert + 1) *
        AcceptingCertificate.budget spare index clock bound gap used bits cert.length word ∧
      (steps machine ⟨.running (entry result), input⟩ k).state =
        .halted (if result = .accept ∧ HaltedCertificate.zeros cert ≤ clock then .accept else .reject) := by
  cases result with
  | reject => exact ⟨1, by omega, by cases input <;> rfl⟩
  | accept =>
    obtain ⟨a, ha, ht⟩ := accept_run spare index clock bound gap used bits master cert word state data hb hw
    have he := steps_TapeEquiv acceptMachine (.running acceptMachine.start) hp a
    have hs := he.1.trans ht
    obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run acceptMachine machine embed MachineState.halted transition _ _ a _ (config_eq hs)
    exact ⟨k, Nat.le_trans hk ha, by simpa only [true_and] using congrArg Config.state hu⟩

/-- Clock cells moved to the gap are charged by remaining+spent. The old
canonical layout is retained as the description/size witness, not rebuilt
with an invalid shape equation for the enlarged gap. -/
theorem budget_bound (L : InstanceNavigation.Layout encoded) (bits : BitString)
    (spare index remaining spent certLength : Nat) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : remaining + spent + bits.length ≤ encoded.length) :
    AcceptingCertificate.budget spare index remaining L.bound (L.gap + spent) L.used bits certLength L.word ≤
      500 * (encoded.length + 5) * (encoded.length + 5) + 6 * certLength := by
  have hs := L.size
  have hq := Nat.mul_le_mul_left (encoded.length + 5) (show 1 ≤ encoded.length + 5 by omega)
  simp only [AcceptingCertificate.budget, Nat.mul_assoc, Nat.mul_one] at hs hq ⊢
  omega

theorem short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    time size certLength ≤ 510 * (size + 5) * (size + 5) * (size + 5) * (size + 5) := by
  have hl : certLength + 1 ≤ (size + 5) * (size + 5) := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have hb : 500 * (size + 5) * (size + 5) + 6 * certLength ≤ 506 * (size + 5) * (size + 5) := by
    simp only [Nat.mul_assoc] at hl ⊢; omega
  have ha : size + 1 ≤ (size + 5) * (size + 5) := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have hm := Nat.mul_le_mul hl hb
  have hq := Nat.mul_le_mul (show 1 ≤ (size + 5) * (size + 5) by exact Nat.mul_pos (by omega) (by omega))
    (Nat.le_refl ((size + 5) * (size + 5)))
  simp only [time, Nat.mul_assoc, Nat.mul_left_comm ((size + 5) * (size + 5)) 506, Nat.one_mul] at hm hq ⊢
  omega

/-- This is the tape supplied by the existing accepting/rejecting state
classification, extended to the runtime gap after previous clock debits. -/
theorem classified_run (M : EffNTM n) (result : HaltState) (bits cert : BitString) (clock remaining spent spare index : Nat)
    (data : List Symbol) (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (ClassifiedRows.outputTape M (.halted result) bits clock
      (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running (entry result), input⟩ k).state =
        .halted (if result = .accept ∧ HaltedCertificate.zeros cert ≤ remaining then .accept else .reject) := by
  obtain ⟨k, hk, ht⟩ := run result spare index remaining L.bound (L.gap + spent) L.used bits
    (instanceCode.encode (⟨n, M⟩, bits, clock)) cert L.word (RetainedStart.stateFrame (Encoding.encodeMachineState (.halted (n := n) result)))
    data L.bound_five L.safe input hp
  have hb := budget_bound L bits spare index remaining spent cert.length hc hl
  have hm := Nat.mul_le_mul (Nat.add_le_add_right (CertificateStream.work_le_length cert) 1) hb
  exact ⟨k, by unfold time; omega, ht⟩

/-- The branch's actual halt result agrees with the original interpreter,
including zero fuel, ignored trailing ones, and arbitrary pending indices. -/
theorem semantic_run (M : EffNTM n) (c : Config n) (result : HaltState) (bits cert : BitString)
    (clock remaining spent spare index pending : Nat) (data : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hs : c.state = .halted result)
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (ClassifiedRows.outputTape M (.halted result) bits clock
      (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running (entry result), input⟩ k).state =
        .halted (if (replayStream M c remaining pending cert).accepts then .accept else .reject) := by
  obtain ⟨k, hk, ht⟩ := classified_run M result bits cert clock remaining spent spare index data L hc hl input hp
  refine ⟨k, hk, ?_⟩
  cases result
  · simpa only [HaltedCertificate.accepting M c remaining pending cert hs, decide_eq_true_eq, true_and] using ht
  · simpa only [HaltedCertificate.rejecting M c remaining pending cert hs, Bool.false_eq_true, ↓reduceIte,
      show ¬ HaltState.reject = .accept by decide, false_and] using ht

end PNP.Complexity.HaltControl
