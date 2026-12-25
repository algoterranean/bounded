import PNP.TM.CertificateClock
import PNP.TM.CertificateQueue
import PNP.Complexity.HaltedCertificate

/-! Complete the certificate suffix after a simulated accepting halt.
Indices are ignored, each zero terminator spends one physical clock unit,
and an unterminated all-ones suffix accepts even with clock zero. -/
namespace PNP.TM.AcceptingCertificate
open PNP.Strings PNP.Complexity SegmentScan Tape

def cursor := CertificateClock.cursor

def frontEmbed (q : Fin 13) : Fin 88 := ⟨q.val, by omega⟩
def clockEmbed (q : Fin 75) : Fin 88 := ⟨13 + q.val, by omega⟩
def clockResume : HaltState → MachineState 88
  | .accept => .running 0
  | .reject => .halted .reject

def machine : TM 88 where
  start := 0
  transition := fun q s =>
    if h : q.val < 10 then
      let tr := CertificateQueue.machine.transition ⟨q.val, by omega⟩ s
      ⟨Subroutine.mapState frontEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if q.val = 10 then ⟨.running (clockEmbed CertificateClock.machine.start), s, .stay⟩
    else if q.val = 11 then ⟨.running 0, s, .stay⟩
    else if q.val = 12 then ⟨.halted .accept, s, .stay⟩
    else
      let tr := CertificateClock.machine.transition ⟨q.val - 13, by omega⟩ s
      ⟨Subroutine.mapState clockEmbed clockResume tr.nextState, tr.write, tr.move⟩

def budget (spare index clock bound gap used : Nat) (bits : BitString) (certLength : Nat) (word : List Symbol) : Nat :=
  4 * spare + 4 * index + 6 * (clock + gap) + 12 * bits.length + 2 * bound + 2 * word.length + 6 * certLength + 2 * used + 80

theorem front_transition (q next : Fin 13) (s : Symbol)
    (hn : (CertificateQueue.machine.transition q s).nextState = .running next) :
    machine.transition (frontEmbed q) s = ⟨.running (frontEmbed next),
      (CertificateQueue.machine.transition q s).write, (CertificateQueue.machine.transition q s).move⟩ := by
  have hq : q.val < 10 := by
    by_cases h : q.val < 10
    · exact h
    have he : q.val = 10 ∨ q.val = 11 ∨ q.val = 12 := by omega
    rcases he with he | he | he <;> simp [CertificateQueue.machine, he] at hn
  simp [machine, frontEmbed, hq, hn, Subroutine.mapState]

theorem clock_transition (q : Fin 75) (s : Symbol) : machine.transition (clockEmbed q) s =
    ⟨Subroutine.mapState clockEmbed clockResume (CertificateClock.machine.transition q s).nextState,
      (CertificateClock.machine.transition q s).write, (CertificateClock.machine.transition q s).move⟩ := by
  simp [machine, clockEmbed, show ¬ 13 + q.val < 10 by omega, show ¬ 13 + q.val = 10 by omega,
    show ¬ 13 + q.val = 11 by omega, show ¬ 13 + q.val = 12 by omega]

theorem dispatch (r : Option Bool) (tape : Tape) : steps machine ⟨.running (frontEmbed (CertificateQueue.done r)), tape⟩ 1 =
    ⟨(match r with
      | none => .halted .accept
      | some true => .running 0
      | some false => .running (clockEmbed CertificateClock.machine.start)), tape⟩ := by
  cases r with
  | none => cases tape <;> rfl
  | some b => cases b <;> cases tape <;> rfl

theorem front_run (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol) :
    ∃ k, k ≤ 4 * cert.length + 5 ∧
      steps machine ⟨.running 0, cursor spare index clock bound gap used bits master cert word state data⟩ k =
        ⟨.running (frontEmbed (CertificateQueue.done (CertificateStream.front cert))),
          cursor spare index clock bound gap used bits master (CertificateStream.advance cert) word state data⟩ := by
  obtain ⟨k, hk, ht⟩ := CertificateQueue.run cert (CertificateRoute.sourceFrame master state)
    (MasterRoute.continuation spare index clock bound gap used bits word data)
  have hm := Subroutine.steps_running CertificateQueue.machine machine frontEmbed
    (fun q s next => front_transition q next s) _ k _ (congrArg Config.state ht)
  rw [ht] at hm
  exact ⟨k, hk, hm⟩

theorem clock_run (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * CertificateClock.distance spare index (clock + 1) bound gap used bits cert word +
      2 * spare + 2 * index + 4 * clock + 8 * bits.length + 59 ∧
      steps machine ⟨.running (clockEmbed CertificateClock.machine.start),
        cursor spare index (clock + 1) bound gap used bits master cert word state data⟩ k =
        ⟨.running 0, cursor spare index clock bound (gap + 1) used bits master cert word state data⟩ := by
  obtain ⟨a, ha, ht⟩ := CertificateClock.run spare index clock bound gap used bits master cert word state data hb hw
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run CertificateClock.machine machine clockEmbed clockResume clock_transition _ _ a .accept ht
  exact ⟨k, Nat.le_trans hk ha, hu⟩

theorem clock_empty (spare index bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ CertificateClock.distance spare index 0 bound gap used bits cert word + spare + index + 23 ∧
      (steps machine ⟨.running (clockEmbed CertificateClock.machine.start),
        cursor spare index 0 bound gap used bits master cert word state data⟩ k).state = .halted .reject := by
  obtain ⟨a, tape, ha, ht⟩ := CertificateClock.empty spare index bound gap used bits master cert word state data hb hw
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run CertificateClock.machine machine clockEmbed clockResume clock_transition _ _ a .reject ht
  exact ⟨k, Nat.le_trans hk ha, congrArg Config.state hu⟩

theorem run (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (CertificateStream.work cert + 1) * budget spare index clock bound gap used bits cert.length word ∧
      (steps machine ⟨.running 0, cursor spare index clock bound gap used bits master cert word state data⟩ k).state =
        .halted (if HaltedCertificate.zeros cert ≤ clock then .accept else .reject) ∧
      (HaltedCertificate.zeros cert ≤ clock →
        (steps machine ⟨.running 0, cursor spare index clock bound gap used bits master cert word state data⟩ k).tape =
          cursor spare index (clock - HaltedCertificate.zeros cert) bound (gap + HaltedCertificate.zeros cert) used
            bits master (List.replicate cert.length true) word state data) := by
  generalize hmeasure : CertificateStream.work cert = measure
  induction measure using Nat.strongRecOn generalizing cert clock gap with
  | ind measure ih =>
    obtain ⟨a, ha, ht⟩ := front_run spare index clock bound gap used bits master cert word state data
    cases hf : CertificateStream.front cert with
    | none =>
      obtain ⟨hcert, hz⟩ := HaltedCertificate.front_none cert hf
      have hadv : CertificateStream.advance cert = cert := by simp [CertificateStream.advance, hf]
      have he : steps machine ⟨.running 0, cursor spare index clock bound gap used bits master cert word state data⟩ (a + 1) =
          ⟨.halted .accept, cursor spare index clock bound gap used bits master cert word state data⟩ := by
        rw [steps_add, ht, hf, dispatch, hadv]
      have ht0 : a + 1 ≤ budget spare index clock bound gap used bits cert.length word := by unfold budget; omega
      refine ⟨a + 1, Nat.le_trans ht0 (Nat.le_mul_of_pos_left _ (by omega)), ?_, ?_⟩
      · simp only [he, hz, Nat.zero_le, ↓reduceIte]
      · intro _
        simpa only [he, hz, Nat.sub_zero, Nat.add_zero] using congrArg (fun c => cursor spare index clock bound gap used bits master c word state data) hcert
    | some b =>
      have hp := CertificateStream.front_progress cert b hf
      have hz := HaltedCertificate.advance cert b hf
      have hl := CertificateStream.advance_length cert
      have hwork : CertificateStream.work (CertificateStream.advance cert) < measure := by omega
      cases b with
      | true =>
        simp only [↓reduceIte, Nat.add_zero] at hz
        obtain ⟨k, hk, hu, hv⟩ := ih _ hwork clock gap (CertificateStream.advance cert) rfl
        have he : steps machine ⟨.running 0, cursor spare index clock bound gap used bits master cert word state data⟩ (a + 1 + k) =
            steps machine ⟨.running 0, cursor spare index clock bound gap used bits master (CertificateStream.advance cert) word state data⟩ k := by
          rw [steps_add, steps_add, ht, hf, dispatch]
        rw [hl] at hk
        refine ⟨a + 1 + k, ?_, ?_, ?_⟩
        · have hcost : a + 1 ≤ budget spare index clock bound gap used bits cert.length word := by unfold budget; omega
          have hm : measure + 1 = (CertificateStream.work (CertificateStream.advance cert) + 1) + 1 := by omega
          rw [hm, Nat.add_mul, Nat.one_mul]
          omega
        · simpa only [he, hz] using hu
        · intro h
          have hv' := hv (by omega)
          simpa only [he, hz, hl] using hv'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hz
        cases clock with
        | zero =>
          obtain ⟨k, hk, hu⟩ := clock_empty spare index bound gap used bits master (CertificateStream.advance cert) word state data hb hw
          have he : steps machine ⟨.running 0, cursor spare index 0 bound gap used bits master cert word state data⟩ (a + 1 + k) =
              steps machine ⟨.running (clockEmbed CertificateClock.machine.start),
                cursor spare index 0 bound gap used bits master (CertificateStream.advance cert) word state data⟩ k := by
            rw [steps_add, steps_add, ht, hf, dispatch]
          have hcost : a + 1 + k ≤ budget spare index 0 bound gap used bits cert.length word := by
            simp only [CertificateClock.distance, MasterRoute.path_length, hl] at hk
            unfold budget; omega
          refine ⟨a + 1 + k, Nat.le_trans hcost (Nat.le_mul_of_pos_left _ (by omega)), ?_, ?_⟩
          · simpa only [he, show ¬ HaltedCertificate.zeros cert ≤ 0 by omega, ↓reduceIte] using hu
          · intro h; omega
        | succ clock =>
          obtain ⟨c, hc, hcRun⟩ := clock_run spare index clock bound gap used bits master (CertificateStream.advance cert) word state data hb hw
          obtain ⟨k, hk, hu, hv⟩ := ih _ hwork clock (gap + 1) (CertificateStream.advance cert) rfl
          have hB : budget spare index clock bound (gap + 1) used bits (CertificateStream.advance cert).length word =
              budget spare index (clock + 1) bound gap used bits cert.length word := by rw [hl]; unfold budget; omega
          rw [hB] at hk
          have he : steps machine ⟨.running 0, cursor spare index (clock + 1) bound gap used bits master cert word state data⟩ (a + 1 + c + k) =
              steps machine ⟨.running 0, cursor spare index clock bound (gap + 1) used bits master (CertificateStream.advance cert) word state data⟩ k := by
            rw [steps_add, steps_add, steps_add, ht, hf, dispatch, hcRun]
          have hcost : a + 1 + c ≤ budget spare index (clock + 1) bound gap used bits cert.length word := by
            simp only [CertificateClock.distance, MasterRoute.path_length, hl] at hc
            unfold budget; omega
          refine ⟨a + 1 + c + k, ?_, ?_, ?_⟩
          · have hm : measure + 1 = (CertificateStream.work (CertificateStream.advance cert) + 1) + 1 := by omega
            rw [hm, Nat.add_mul, Nat.one_mul]
            omega
          · have hiff : HaltedCertificate.zeros cert ≤ clock + 1 ↔ HaltedCertificate.zeros (CertificateStream.advance cert) ≤ clock := by omega
            simpa only [he, hiff] using hu
          · intro h
            have hv' := hv (by omega)
            have hclock : clock - HaltedCertificate.zeros (CertificateStream.advance cert) = clock + 1 - HaltedCertificate.zeros cert := by omega
            have hgap : gap + 1 + HaltedCertificate.zeros (CertificateStream.advance cert) = gap + HaltedCertificate.zeros cert := by omega
            simpa only [he, hclock, hgap, hl] using hv'

theorem run_equiv (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) (input : Tape)
    (hp : TapeEquiv input (cursor spare index clock bound gap used bits master cert word state data)) :
    ∃ k, k ≤ (CertificateStream.work cert + 1) * budget spare index clock bound gap used bits cert.length word ∧
      (steps machine ⟨.running 0, input⟩ k).state = .halted (if HaltedCertificate.zeros cert ≤ clock then .accept else .reject) ∧
      (HaltedCertificate.zeros cert ≤ clock → TapeEquiv (steps machine ⟨.running 0, input⟩ k).tape
        (cursor spare index (clock - HaltedCertificate.zeros cert) bound (gap + HaltedCertificate.zeros cert) used
          bits master (List.replicate cert.length true) word state data)) := by
  obtain ⟨k, hk, hs, ht⟩ := run spare index clock bound gap used bits master cert word state data hb hw
  have he := steps_TapeEquiv machine (.running 0) hp k
  refine ⟨k, hk, he.1.trans hs, ?_⟩
  intro h
  simpa only [ht h] using he.2

end PNP.TM.AcceptingCertificate
