import PNP.TM.CertificateLengthGuard
import PNP.Complexity.CertificateInit

/-! Length enforcement followed by the existing syntax and replay-window
initializer. Acceptance means a well-formed instance with a short certificate;
the initialized replay still has to verify that certificate. -/
namespace PNP.Complexity.BoundedCertificateInit
open PNP.Strings PNP.TM TM.Tape UniversalBoundedNP

def tailMachine : TM 1001 := seq CertificateInit.copyMachine InstanceRegister.preparedMachine
def machine : TM 1125 := seq CertificateLengthGuard.rawMachine tailMachine

def time (size certLength : Nat) : Nat := CertificateLengthGuard.rawTime size certLength + CertificateInit.time size certLength

def check (raw : BitString) : Bool := match parseSD raw with
  | some (input, cert) => decide (cert.length ≤ input.length * (input.length + 1)) && (InstanceSyntax.parse input).isSome
  | none => false

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]

theorem tail_run (input cert : BitString) :
    ∃ k, k ≤ CertificateInit.time input.length cert.length ∧
      steps tailMachine ⟨.running tailMachine.start, PairPack.outputTape input cert⟩ k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject), CertificateInit.resultTape input cert⟩ := by
  obtain ⟨a, ha, ht⟩ := CertificateInit.copy_run input cert
  have ha' : a ≤ 40 * (input.length + 1) * (input.length + cert.length + 5) := by
    simp only [CertificateCopy.time, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm input.length 2] at ha ⊢
    omega
  cases hp : RetainedStart.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject CertificateInit.copyMachine InstanceRegister.preparedMachine _ _ a ht
    refine ⟨k, by unfold CertificateInit.time; omega, ?_⟩
    simpa only [CertificateInit.resultTape, hp, InstanceStart.missing_start_rejects input hp,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hu
  | some start =>
    simp only [CertificateInit.preparedResult, hp, Option.isSome_some, ↓reduceIte] at ht
    obtain ⟨b, hb, hu⟩ := InstanceRegister.prepared_run input (CertificateInit.sourceFrame input cert start)
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs CertificateInit.copyMachine InstanceRegister.preparedMachine _ _ _ a b _ ht hu
    exact ⟨k, by unfold CertificateInit.time; omega, by simpa only [CertificateInit.resultTape, hp] using hv⟩

theorem run (input cert : BitString) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state =
        .halted (if cert.length ≤ input.length * (input.length + 1) ∧ (InstanceSyntax.parse input).isSome then .accept else .reject) ∧
      (cert.length ≤ input.length * (input.length + 1) →
        TapeEquiv (steps machine (initConfig machine (encodeSD input cert)) k).tape (CertificateInit.resultTape input cert)) := by
  obtain ⟨a, ha, hs, ht⟩ := CertificateLengthGuard.raw_run input cert
  by_cases h : cert.length ≤ input.length * (input.length + 1)
  · simp only [h, ↓reduceIte, true_and] at hs ⊢
    obtain ⟨b, hb, hu⟩ := tail_run input cert
    have he := steps_TapeEquiv tailMachine (.running tailMachine.start) (ht h) b
    rw [hu] at he
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs CertificateLengthGuard.rawMachine tailMachine _ _ _ a b _ (config_eq hs) (config_eq he.1)
    change steps machine (initConfig machine (encodeSD input cert)) k = _ at hv
    exact ⟨k, by unfold time; omega, congrArg Config.state hv, fun _ => by simpa only [hv] using he.2⟩
  · simp only [h, ↓reduceIte, false_and] at hs ⊢
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject CertificateLengthGuard.rawMachine tailMachine _ _ a (config_eq hs)
    exact ⟨k, by unfold time; omega, congrArg Config.state hu, fun hh => False.elim hh⟩

theorem parsed_run (input bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), []))
    (hc : cert.length ≤ input.length * input.length + input.length) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state = .halted .accept ∧
      TapeEquiv (steps machine (initConfig machine (encodeSD input cert)) k).tape
        (RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame input (CertificateInit.sourceFrame input cert M.start.val))) := by
  have hs : cert.length ≤ input.length * (input.length + 1) := by simpa only [Nat.mul_add, Nat.mul_one] using hc
  obtain ⟨k, hk, ht, hu⟩ := run input cert
  refine ⟨k, hk, ?_, ?_⟩
  · simpa only [hs, (InstanceSyntax.parse_spec input (⟨n, M⟩, bits, clock)).mpr hp, Option.isSome_some, ↓reduceIte, and_self] using ht
  · simpa only [CertificateInit.resultTape, InstanceStart.parsed_start input bits clock M hp,
      InstanceRegister.result_success input bits clock ⟨n, M⟩ (CertificateInit.sourceFrame input cert M.start.val) hp] using hu hs

theorem short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    time size certLength ≤ 154000 * (size + 5) * (size + 5) * (size + 5) * (size + 5) := by
  have hs : size + certLength + 1 ≤ (size + 5) * (size + 5) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have hg := CertificateLengthGuard.raw_time size certLength
  have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hs) hs
  have hi := CertificateInit.short_time size certLength hc
  have hd := Nat.mul_le_mul_left ((size + 5) * (size + 5) * (size + 5)) (show 1 ≤ size + 5 by omega)
  simp only [time, Nat.mul_assoc, Nat.mul_one] at hg hq hi hd ⊢
  omega

theorem time_bound (size certLength cap : Nat) (hs : size + certLength ≤ cap) :
    time size certLength ≤ 154000 * (cap + 5) * (cap + 5) * (cap + 5) := by
  have hg := CertificateLengthGuard.raw_time size certLength
  have hi := CertificateInit.time_bound size certLength cap hs
  have hl : size + certLength + 1 ≤ cap + 5 := by omega
  have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hl) hl
  have hc := Nat.mul_le_mul_right ((cap + 5) * (cap + 5)) (show 1 ≤ cap + 5 by omega)
  simp only [time, Nat.mul_assoc, Nat.one_mul] at hg hi hq hc ⊢
  omega

theorem total_run (raw : BitString) :
    ∃ k, k ≤ 154000 * (raw.length + 5) * (raw.length + 5) * (raw.length + 5) ∧
      (steps machine (initConfig machine raw) k).state = .halted (if check raw then .accept else .reject) := by
  cases hp : parseSD raw with
  | none =>
    obtain ⟨a, tape, ha, ht⟩ := CertificateLengthGuard.raw_reject raw hp
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject CertificateLengthGuard.rawMachine tailMachine _ _ a ht
    refine ⟨k, ?_, ?_⟩
    · have hs := Nat.mul_le_mul_right (raw.length + 5) (show raw.length ≤ raw.length + 5 by omega)
      have hc := Nat.mul_le_mul_right ((raw.length + 5) * (raw.length + 5)) (show 1 ≤ raw.length + 5 by omega)
      have hz := Nat.mul_pos (show 0 < raw.length + 5 by omega) (show 0 < raw.length + 5 by omega)
      simp only [Nat.mul_assoc, Nat.one_mul] at hc ⊢
      omega
    · simpa only [check, hp, Bool.false_eq_true, ↓reduceIte] using congrArg Config.state hu
  | some pair =>
    rcases pair with ⟨input, cert⟩
    have he := PairCompact.parse_reconstruct raw input cert hp
    have hl := congrArg List.length he
    rw [encodeSD_length] at hl
    obtain ⟨k, hk, ht, _⟩ := run input cert
    exact ⟨k, Nat.le_trans hk (time_bound input.length cert.length raw.length (by omega)),
      by simpa only [he, check, hp, Bool.and_eq_true, decide_eq_true_eq] using ht⟩

theorem accepts_iff (raw : BitString) :
    (∃ k, (steps machine (initConfig machine raw) k).state = .halted .accept) ↔ check raw = true := by
  obtain ⟨k, _, ht⟩ := total_run raw
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check raw = true
    · exact h
    simp only [h] at ht
    have he := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, ht⟩)
    rw [hj, ht] at he
    cases he
  · intro h
    exact ⟨k, by simpa only [h, ↓reduceIte] using ht⟩

def timePolynomial : Polynomial := [19250000, 11550000, 2310000, 154000]

theorem timePolynomial_eval (size : Nat) :
    Polynomial.eval timePolynomial size = 154000 * (size + 5) * (size + 5) * (size + 5) := by
  simp only [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero,
    Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem polynomial_time : polyTime machine := by
  refine ⟨timePolynomial, ?_⟩
  intro raw
  obtain ⟨k, hk, ht⟩ := total_run raw
  have hh : (steps machine (initConfig machine raw) k).IsHalted := ⟨_, ht⟩
  change (steps machine (initConfig machine raw) (Polynomial.eval timePolynomial raw.length)).IsHalted
  rw [timePolynomial_eval]
  rw [show 154000 * (raw.length + 5) * (raw.length + 5) * (raw.length + 5) =
    k + (154000 * (raw.length + 5) * (raw.length + 5) * (raw.length + 5) - k) by omega, steps_add, steps_of_halted hh]
  exact hh

end PNP.Complexity.BoundedCertificateInit
