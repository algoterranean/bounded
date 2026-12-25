import PNP.TM.CertificateLengthCleanup
import PNP.TM.PairPack

/-! A complete length guard on the packed pair. Setup constructs the
N(N+1) credit bound from the actual input, the loop checks every certificate
bit, and success erases its work and returns to the original input cursor.
The raw variant first parses and packs a self-delimiting pair. -/
namespace PNP.TM.CertificateLengthGuard
open PNP.Strings PNP.Complexity SegmentScan ProductCounter Tape

def finish : TM 35 := seq CertificateLengthLoop.machine CertificateLengthCleanup.machine
def machine : TM 83 := seq CertificateLengthSetup.machine finish
def rawMachine : TM 124 := seq PairPack.machine machine

def initial (size : Nat) : Digits := ⟨0, size, size + 1, 0⟩
def time (size certLength : Nat) : Nat :=
  4 * size * size + 28 * size + certLength + 34 + (certLength + 1) * (6 * size + 2 * certLength + 19)
def rawTime (size certLength : Nat) : Nat := 10 * (size + 1) * (size + certLength + 3) + time size certLength

def check (raw : BitString) : Bool := match parseSD raw with
  | some (input, cert) => decide (cert.length ≤ input.length * (input.length + 1))
  | none => false

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]

theorem run (input cert : BitString) (later : List Symbol) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine ⟨.running machine.start, CertificateLengthSetup.inputTape input cert later⟩ k).state =
        .halted (if cert.length ≤ input.length * (input.length + 1) then .accept else .reject) ∧
      (cert.length ≤ input.length * (input.length + 1) →
        (steps machine ⟨.running machine.start, CertificateLengthSetup.inputTape input cert later⟩ k).tape =
          CertificateLengthCleanup.outputTape input cert (2 * input.length + 3) later) := by
  obtain ⟨a, ha, ht⟩ := CertificateLengthSetup.run input cert later
  obtain ⟨b, hb, hu, hv⟩ := CertificateLengthLoop.run cert input [] (initial input.length) [] later cert.length input.length
    (input.length + 1) (by simp) (by simp [initial, Digits.height]) rfl (by omega)
  have hcur : CertificateLengthLoop.cursor input [] (initial input.length) [] (cert.map bitToSymbol ++ .mark :: later) =
      CertificateLengthSetup.outputTape input cert later := rfl
  have hcredit : (initial input.length).credit = input.length * (input.length + 1) := rfl
  simp only [hcur, hcredit] at hu hv
  have hbudget : CertificateLengthLoop.budget input.length cert.length input.length (input.length + 1) =
      6 * input.length + 2 * cert.length + 19 := by simp only [CertificateLengthLoop.budget]; omega
  rw [hbudget] at hb
  by_cases h : cert.length ≤ input.length * (input.length + 1)
  · simp only [h, ↓reduceIte] at hu ⊢
    obtain ⟨d, hdh, hdw, _, hd⟩ := hv h
    simp only [List.nil_append] at hd
    have hloop := config_eq hu
    rw [hd] at hloop
    have hclean := CertificateLengthCleanup.run input cert d later
    rw [hdw, hdh] at hclean
    have he : input.length + 1 + input.length + 2 = 2 * input.length + 3 := by omega
    rw [he] at hclean
    obtain ⟨c, hc, hw⟩ := seq_bounded_runs CertificateLengthLoop.machine CertificateLengthCleanup.machine _ _ _ b
      (input.length + cert.length + 2 * (input.length + 1) + 2 * input.length + 7) .accept hloop hclean
    obtain ⟨k, hk, hx⟩ := seq_bounded_runs CertificateLengthSetup.machine finish _ _ _ a c .accept ht hw
    exact ⟨k, by unfold time; omega, congrArg Config.state hx, fun _ => congrArg Config.tape hx⟩
  · simp only [h, ↓reduceIte] at hu ⊢
    obtain ⟨c, hc, hw⟩ := seq_bounded_reject CertificateLengthLoop.machine CertificateLengthCleanup.machine _ _ b (config_eq hu)
    obtain ⟨k, hk, hx⟩ := seq_bounded_runs CertificateLengthSetup.machine finish _ _ _ a c .reject ht hw
    exact ⟨k, by unfold time; omega, congrArg Config.state hx, fun hh => False.elim hh⟩

theorem run_equiv (input cert : BitString) (later : List Symbol) (tape : Tape)
    (hp : TapeEquiv tape (CertificateLengthSetup.inputTape input cert later)) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine ⟨.running machine.start, tape⟩ k).state =
        .halted (if cert.length ≤ input.length * (input.length + 1) then .accept else .reject) ∧
      (cert.length ≤ input.length * (input.length + 1) →
        TapeEquiv (steps machine ⟨.running machine.start, tape⟩ k).tape (CertificateLengthSetup.inputTape input cert later)) := by
  obtain ⟨k, hk, hs, ht⟩ := run input cert later
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  refine ⟨k, hk, he.1.trans hs, ?_⟩
  intro h
  have hc := ht h
  exact (he.2.trans (by rw [hc]; exact CertificateLengthCleanup.output_equiv input cert _ later))

theorem packed (input cert : BitString) :
    PairPack.outputTape input cert = CertificateLengthSetup.inputTape input cert (List.replicate (input.length + 1) .blank) := by
  simp only [PairPack.outputTape, CertificateCopy.layout, CertificateLengthSetup.inputTape,
    List.reverse_nil, List.map_nil, List.nil_append, List.append_nil]

theorem raw_run (input cert : BitString) :
    ∃ k, k ≤ rawTime input.length cert.length ∧
      (steps rawMachine (initConfig rawMachine (encodeSD input cert)) k).state =
        .halted (if cert.length ≤ input.length * (input.length + 1) then .accept else .reject) ∧
      (cert.length ≤ input.length * (input.length + 1) →
        TapeEquiv (steps rawMachine (initConfig rawMachine (encodeSD input cert)) k).tape (PairPack.outputTape input cert)) := by
  obtain ⟨a, ha, ht⟩ := PairPack.raw_run input cert
  obtain ⟨b, hb, hu, hv⟩ := run_equiv input cert (List.replicate (input.length + 1) .blank) (PairPack.outputTape input cert)
    (by rw [packed]; exact TapeEquiv.refl _)
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs PairPack.machine machine _ _ _ a b _ ht (config_eq hu)
  change steps rawMachine (initConfig rawMachine (encodeSD input cert)) k = _ at hw
  refine ⟨k, by unfold rawTime; omega, congrArg Config.state hw, ?_⟩
  intro h
  rw [hw, packed]
  simpa only [packed] using hv h

theorem raw_reject (raw : BitString) (hp : parseSD raw = none) :
    ∃ k tape, k ≤ raw.length * (raw.length + 5) + 4 ∧
      steps rawMachine (initConfig rawMachine raw) k = ⟨.halted .reject, tape⟩ := by
  obtain ⟨a, tape, ha, ht⟩ := PairPack.raw_reject raw hp
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject PairPack.machine machine _ _ a ht
  exact ⟨k, tape, Nat.le_trans hk ha, hu⟩

theorem raw_time (size certLength : Nat) : rawTime size certLength ≤ 100 * (size + certLength + 1) * (size + certLength + 1) := by
  simp only [rawTime, time, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
    Nat.mul_left_comm certLength 6, Nat.mul_left_comm certLength 2, Nat.mul_comm certLength size]
  omega

theorem certificate_bound (size : Nat) : Polynomial.eval [0, 1, 1] size = size * (size + 1) := by
  simp [Polynomial.eval, Nat.mul_add, Nat.add_comm]

theorem total_raw (raw : BitString) :
    ∃ k, k ≤ 100 * (raw.length + 1) * (raw.length + 1) ∧
      (steps rawMachine (initConfig rawMachine raw) k).state = .halted (if check raw then .accept else .reject) := by
  cases hp : parseSD raw with
  | none =>
    obtain ⟨k, tape, hk, ht⟩ := raw_reject raw hp
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hk ⊢
      omega
    · simp only [ht, check, hp, Bool.false_eq_true, ↓reduceIte]
  | some pair =>
    rcases pair with ⟨input, cert⟩
    have hr := PairCompact.parse_reconstruct raw input cert hp
    obtain ⟨k, hk, ht, _⟩ := raw_run input cert
    refine ⟨k, ?_, ?_⟩
    · have hl : input.length + cert.length ≤ raw.length := by
        rw [← hr, encodeSD_length]
        omega
      exact Nat.le_trans hk (Nat.le_trans (raw_time input.length cert.length)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by omega : input.length + cert.length + 1 ≤ raw.length + 1)) (by omega)))
    · simpa only [hr, check, hp, decide_eq_true_eq] using ht

end PNP.TM.CertificateLengthGuard
