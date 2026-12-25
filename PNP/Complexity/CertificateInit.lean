import PNP.TM.PairPack
import PNP.TM.FramedStart
import PNP.Complexity.InstanceNavigation

/-! Initialize from the actual self-delimiting input/certificate pair.
The certificate lies between the immutable master and the working copy.
The parser and window initializer preserve that entire older frame, on
acceptance and rejection. Navigation must cross this extra certificate field;
the older certificate-free route is not an entry contract for this layout. -/

namespace PNP.Complexity.CertificateInit

open PNP.Strings PNP.TM UniversalBoundedNP

def later (input cert : BitString) : List Symbol :=
  cert.map bitToSymbol ++ .mark :: List.replicate (input.length + 1) .blank

def sourceFrame (input cert : BitString) (start : Nat) : List Symbol :=
  (cert.map bitToSymbol).reverse ++ .mark :: StartBackup.sourceFrame input start

def copyMachine : TM 25 := seq FramedStart.machine CertificateCopy.machine
def prepareMachine : TM 66 := seq PairPack.machine copyMachine
def machine : TM 1042 := seq prepareMachine InstanceRegister.preparedMachine

def preparedResult (input cert : BitString) : Tape :=
  match RetainedStart.parse input with
  | none => FramedStart.resultTape input (later input cert)
  | some start => StateBound.inputTape input (sourceFrame input cert start)

theorem copy_run (input cert : BitString) :
    ∃ k, k ≤ 8 * (input.length + 2) * (input.length + 2) + CertificateCopy.time input.length cert.length ∧
      steps copyMachine ⟨.running copyMachine.start, PairPack.outputTape input cert⟩ k =
        ⟨.halted (if (RetainedStart.parse input).isSome then .accept else .reject), preparedResult input cert⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedStart.run input (later input cert)
  have hin : PairPack.outputTape input cert = FramedStart.inputTape input (later input cert) := by
    simp [PairPack.outputTape, CertificateCopy.layout, FramedStart.inputTape, later]
  rw [← hin] at ht
  cases hp : RetainedStart.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject FramedStart.machine CertificateCopy.machine _ _ a ht
    exact ⟨k, by omega, by simpa only [preparedResult, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hu⟩
  | some start =>
    simp only [hp, Option.isSome_some, ↓reduceIte, FramedStart.result_success input (later input cert) start hp] at ht
    have hc := CertificateCopy.copy_exact input cert 1 (.mark :: RetainedStart.stateFrame start) []
    have hc' : steps CertificateCopy.machine ⟨.running CertificateCopy.machine.start,
        FramedStart.outputTape input start (later input cert)⟩ (CertificateCopy.time input.length cert.length) =
        ⟨.halted .accept, StateBound.inputTape input (sourceFrame input cert start)⟩ := by
      simpa [CertificateCopy.layout, CertificateCopy.copiedTape, FramedStart.outputTape, later,
        StateBound.inputTape, sourceFrame, StartBackup.sourceFrame] using hc
    obtain ⟨k, hk, hu⟩ := seq_bounded_runs FramedStart.machine CertificateCopy.machine _ _ _ a _ .accept ht hc'
    exact ⟨k, by omega, by simpa only [preparedResult, hp, Option.isSome_some, ↓reduceIte] using hu⟩

theorem prepare_run (input cert : BitString) :
    ∃ k, k ≤ 40 * (input.length + 1) * (input.length + cert.length + 5) ∧
      steps prepareMachine (initConfig prepareMachine (encodeSD input cert)) k =
        ⟨.halted (if (RetainedStart.parse input).isSome then .accept else .reject), preparedResult input cert⟩ := by
  obtain ⟨a, ha, h0⟩ := PairPack.raw_run input cert
  obtain ⟨b, hb, h1⟩ := copy_run input cert
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs PairPack.machine copyMachine _ _ _ a b _ h0 h1
  refine ⟨k, ?_, ht⟩
  simp only [CertificateCopy.time, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at ha hb ⊢
  rw [← Nat.mul_assoc input.length 2 input.length, ← Nat.mul_assoc input.length 2 cert.length,
    Nat.mul_comm input.length 2] at hb
  simp only [Nat.mul_assoc] at hb
  omega

def resultTape (input cert : BitString) : Tape :=
  match RetainedStart.parse input with
  | none => preparedResult input cert
  | some start => InstanceRegister.resultTape input (sourceFrame input cert start)

def time (length certLength : Nat) : Nat :=
  40 * (length + 1) * (length + certLength + 5) + 152000 * (length + 5) * (length + 5) * (length + 5)

/-- Every encoded pair is handled, including malformed instances and
certificates of arbitrary length. Only the isolated instance is parsed. -/
theorem run (input cert : BitString) :
    ∃ k, k ≤ time input.length cert.length ∧
      steps machine (initConfig machine (encodeSD input cert)) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject), resultTape input cert⟩ := by
  obtain ⟨a, ha, h0⟩ := prepare_run input cert
  cases hp : RetainedStart.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨k, hk, ht⟩ := seq_bounded_reject prepareMachine InstanceRegister.preparedMachine _ _ a h0
    exact ⟨k, by unfold time; omega, by simpa only [resultTape, hp, InstanceStart.missing_start_rejects input hp,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using ht⟩
  | some start =>
    simp only [preparedResult, hp, Option.isSome_some, ↓reduceIte] at h0
    obtain ⟨b, hb, h1⟩ := InstanceRegister.prepared_run input (sourceFrame input cert start)
    obtain ⟨k, hk, ht⟩ := seq_bounded_runs prepareMachine InstanceRegister.preparedMachine _ _ _ a b _ h0 h1
    exact ⟨k, by unfold time; omega, by simpa only [resultTape, hp] using ht⟩

theorem short_time (length certLength : Nat) (hc : certLength ≤ length * length + length) :
    time length certLength ≤ 153000 * (length + 5) * (length + 5) * (length + 5) := by
  have hs : length + certLength + 5 ≤ (length + 5) * (length + 5) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (show length + 1 ≤ length + 5 by omega)) hs
  simp only [time, Nat.mul_assoc] at hm ⊢
  omega

theorem short_run (input cert : BitString) (hc : cert.length ≤ input.length * input.length + input.length) :
    ∃ k, k ≤ 153000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps machine (initConfig machine (encodeSD input cert)) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject), resultTape input cert⟩ := by
  obtain ⟨k, hk, ht⟩ := run input cert
  exact ⟨k, Nat.le_trans hk (short_time input.length cert.length hc), ht⟩

theorem parsed_run (input bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ time input.length cert.length ∧
      steps machine (initConfig machine (encodeSD input cert)) k =
        ⟨.halted .accept, RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame input (sourceFrame input cert M.start.val))⟩ := by
  obtain ⟨k, hk, ht⟩ := run input cert
  refine ⟨k, hk, ?_⟩
  simpa only [resultTape, InstanceStart.parsed_start input bits clock M hp,
    (InstanceSyntax.parse_spec input (⟨n, M⟩, bits, clock)).mpr hp, Option.isSome_some, ↓reduceIte,
    InstanceRegister.result_success input bits clock ⟨n, M⟩ (sourceFrame input cert M.start.val) hp] using ht

/-- The protected frame survives either parser outcome once the two input
headers are present. This includes the actual master and retained start. -/
theorem preserves_certificate (input cert : BitString) (start : Nat) (hp : RetainedStart.parse input = some start) :
    ∃ k before, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).IsHalted ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).tape.left =
        before ++ .mark :: ((cert.map bitToSymbol).reverse ++ .mark :: StartBackup.sourceFrame input start) := by
  obtain ⟨k, hk, ht⟩ := run input cert
  obtain ⟨before, hb⟩ := InstanceRegister.result_preserves_older input (sourceFrame input cert start)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]; exact ⟨_, rfl⟩
  · simpa only [ht, resultTape, hp, sourceFrame] using hb

def controlFrame (input bits cert : BitString) (clock start : Nat) : List Symbol :=
  RegisteredWindow.frame bits clock (InstanceSyntax.descriptionFrame input (sourceFrame input cert start))

theorem parsed_represents (input bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state = .halted .accept ∧
      WindowRegister.Represents (2 * clock + 1) (controlFrame input bits cert clock M.start.val)
        (controlFrame input bits cert clock M.start.val)
        (TapeWindow.tape bits clock (controlFrame input bits cert clock M.start.val) [])
        (steps machine (initConfig machine (encodeSD input cert)) k).tape := by
  obtain ⟨k, hk, ht⟩ := parsed_run input bits cert clock M hp
  refine ⟨k, hk, by rw [ht], ?_⟩
  rw [ht]
  exact WindowRegister.initial bits clock (controlFrame input bits cert clock M.start.val)
    (controlFrame input bits cert clock M.start.val) []

/-- The protected certificate adds its length, rather than a new workspace
recurrence, to the existing quadratic initialized span. -/
theorem parsed_span (input bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) :
    tapeSpan (resultTape input cert) ≤ 65 * (input.length + 5) * (input.length + 5) + cert.length := by
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout input bits clock M hp
  have hs := L.size
  have hc := InstanceNavigation.parsed_length input bits clock M hp
  have hi := instanceCode.parsed_length hp
  rw [instance_encode_length] at hi
  simp only [encodeMachine, List.length_append, PrefixCode.encodeNat_length, List.length_nil] at hi
  simp only [resultTape, InstanceStart.parsed_start input bits clock M hp]
  rw [InstanceRegister.result_success input bits clock ⟨n, M⟩ (sourceFrame input cert M.start.val) hp,
    RegisteredWindow.output_span, L.shape]
  simp only [MasterRoute.description, MasterRoute.middle, OuterCounter.frame, TripleMark.delimiter,
    sourceFrame, StartBackup.sourceFrame, RetainedStart.stateFrame, List.length_append,
    List.length_replicate, List.length_reverse, List.length_map, List.length_cons, List.length_nil]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hs ⊢
  omega

theorem invalid_pair (raw : BitString) (hp : parseSD raw = none) :
    ∃ k tape, k ≤ raw.length * (raw.length + 5) + 4 ∧
      steps machine (initConfig machine raw) k = ⟨.halted .reject, tape⟩ := by
  obtain ⟨a, tape, ha, h0⟩ := PairPack.raw_reject raw hp
  obtain ⟨b, hb, h1⟩ := seq_bounded_reject PairPack.machine copyMachine _ _ a h0
  obtain ⟨k, hk, h2⟩ := seq_bounded_reject prepareMachine InstanceRegister.preparedMachine _ _ b h1
  exact ⟨k, tape, by omega, h2⟩

theorem time_bound (length certLength cap : Nat) (hs : length + certLength ≤ cap) :
    time length certLength ≤ 153000 * (cap + 5) * (cap + 5) * (cap + 5) := by
  have hl : length + 5 ≤ cap + 5 := by omega
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (show length + 1 ≤ cap + 5 by omega))
    (show length + certLength + 5 ≤ cap + 5 by omega)
  have hi := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 152000 hl) hl) hl
  have hq := Nat.mul_le_mul_left ((cap + 5) * (cap + 5)) (show 1 ≤ cap + 5 by omega)
  simp only [time, Nat.mul_assoc, Nat.mul_one] at hp hi hq ⊢
  omega

def parse (raw : BitString) := do
  let (input, _) ← parseSD raw
  InstanceSyntax.parse input

/-- Total syntax recognition and initialization on every binary raw word.
Routine acceptance validates the instance; it does not verify the certificate. -/
theorem total_run (raw : BitString) :
    ∃ k tape, k ≤ 153000 * (raw.length + 5) * (raw.length + 5) * (raw.length + 5) ∧
      steps machine (initConfig machine raw) k =
        ⟨.halted (if (parse raw).isSome then .accept else .reject), tape⟩ := by
  cases hp : parseSD raw with
  | none =>
    obtain ⟨k, tape, hk, ht⟩ := invalid_pair raw hp
    have hs := Nat.mul_le_mul_right (raw.length + 5) (show raw.length ≤ raw.length + 5 by omega)
    have hq := Nat.mul_le_mul_left ((raw.length + 5) * (raw.length + 5)) (show 1 ≤ raw.length + 5 by omega)
    have hz : 1 ≤ (raw.length + 5) * (raw.length + 5) := Nat.mul_pos (by omega) (by omega)
    refine ⟨k, tape, ?_, by simpa only [parse, hp, Option.bind_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using ht⟩
    simp only [Nat.mul_assoc, Nat.mul_one] at hq ⊢
    omega
  | some pair =>
    obtain ⟨input, cert⟩ := pair
    have he := PairCompact.parse_reconstruct raw input cert hp
    have hl := congrArg List.length he
    rw [encodeSD_length] at hl
    obtain ⟨k, hk, ht⟩ := run input cert
    rw [he] at ht
    exact ⟨k, _, Nat.le_trans hk (time_bound input.length cert.length raw.length (by omega)),
      by simpa only [parse, hp, Option.bind_some] using ht⟩

theorem accepts_iff (raw : BitString) :
    (∃ k, (steps machine (initConfig machine raw) k).state = .halted .accept) ↔
      (parse raw).isSome = true := by
  obtain ⟨k, tape, _, ht⟩ := total_run raw
  constructor
  · rintro ⟨j, hj⟩
    by_cases hp : (parse raw).isSome = true
    · exact hp
    have hk := congrArg Config.state ht
    simp only [hp] at hk
    have he := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
    rw [hj, hk] at he
    cases he
  · intro hp
    exact ⟨k, by simpa only [hp, ↓reduceIte] using congrArg Config.state ht⟩

theorem polynomial_time : polyTime machine := by
  refine ⟨InstanceStart.timePolynomial, ?_⟩
  intro raw
  obtain ⟨k, tape, hk, ht⟩ := total_run raw
  have hh : (steps machine (initConfig machine raw) k).IsHalted := by rw [ht]; exact ⟨_, rfl⟩
  change (steps machine (initConfig machine raw) (Polynomial.eval InstanceStart.timePolynomial raw.length)).IsHalted
  rw [InstanceStart.timePolynomial_eval]
  rw [show 153000 * (raw.length + 5) * (raw.length + 5) * (raw.length + 5) =
    k + (153000 * (raw.length + 5) * (raw.length + 5) * (raw.length + 5) - k) by omega, steps_add, steps_of_halted hh]
  exact hh

end PNP.Complexity.CertificateInit
