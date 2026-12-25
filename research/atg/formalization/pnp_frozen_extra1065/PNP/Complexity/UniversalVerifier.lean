import PNP.Complexity.BoundedCertificateInit
import PNP.Complexity.ReplayLoop

/-! A complete fixed finite verifier for universal clock-bounded acceptance.
It starts on raw binary input, enforces the certificate bound, validates and
initializes the instance, and executes the replay loop on the actual output.
The standard `seq` redirects initialization's accepting transition directly
into replay; the time bound includes both components without a cursor reset. -/
namespace PNP.Complexity.UniversalVerifier
open PNP.Strings PNP.TM Tape UniversalBoundedNP

def machine : TM 3633 := seq BoundedCertificateInit.machine ReplayLoop.machine

def check (raw : BitString) : Bool := match parseSD raw with
  | some (input, cert) => boundedVerifier input cert
  | none => false

def time (size certLength : Nat) : Nat := BoundedCertificateInit.time size certLength +
  805 * (size + 5) * (size + 5) * (size + 5) * (size + 5)

def rawTime (size : Nat) : Nat := 154805 * (size + 5) * (size + 5) * (size + 5) * (size + 5)

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]

theorem certificate_bound (size : Nat) : Polynomial.eval [0, 1, 1] size = size * size + size := by
  simp only [Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one]
  omega

theorem stream_parse (input cert : BitString) : verifyStreamEncoded input cert =
    match InstanceSyntax.parse input with
    | some (⟨_, M⟩, bits, clock) => verifyStream M bits clock cert
    | none => false := by
  cases hp : InstanceSyntax.parse input with
  | some value =>
    obtain ⟨⟨n, M⟩, bits, clock⟩ := value
    simp only [verifyStreamEncoded, (InstanceSyntax.parse_spec input _).mp hp]
  | none =>
    cases hi : instanceCode.parse input with
    | none => simp only [verifyStreamEncoded, hi]
    | some pair =>
      obtain ⟨⟨⟨n, M⟩, bits, clock⟩, suffix⟩ := pair
      cases suffix with
      | nil =>
        have hh := (InstanceSyntax.parse_spec input _).mpr hi
        rw [hp] at hh
        cases hh
      | cons b suffix => simp only [verifyStreamEncoded, hi]

/-- Both acceptance and rejection of replay are reached from the exact
initialized tape produced by the first component on the raw encoded pair. -/
theorem parsed_run (input bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), []))
    (hc : cert.length ≤ input.length * input.length + input.length) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state =
        .halted (if verifyStream M bits clock cert then .accept else .reject) := by
  obtain ⟨a, ha, hs, ht⟩ := BoundedCertificateInit.parsed_run input bits cert clock M hp hc
  have he : instanceCode.encode (⟨n, M⟩, bits, clock) = input := by
    simpa only [List.append_nil] using instanceCode.reconstruct input (⟨n, M⟩, bits, clock) [] hp
  let middle := (steps BoundedCertificateInit.machine (initConfig BoundedCertificateInit.machine (encodeSD input cert)) a).tape
  obtain ⟨b, hb, hu⟩ := ReplayLoop.initialized_run M bits cert clock middle (by rw [he]; exact ht)
  rw [he] at hb
  have hsize := InstanceNavigation.parsed_length input bits clock M hp
  have hloop := ReplayLoop.short_time input.length cert.length clock hc (by omega)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs BoundedCertificateInit.machine ReplayLoop.machine _ _ _ a b _
    (config_eq hs) (config_eq hu)
  exact ⟨k, by unfold time; omega, congrArg Config.state hv⟩

/-- Syntax and length rejection stop the composed machine before replay. -/
theorem pair_reject (input cert : BitString)
    (h : ¬ (cert.length ≤ input.length * input.length + input.length ∧ (InstanceSyntax.parse input).isSome = true)) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state = .halted .reject := by
  obtain ⟨a, ha, hs, _⟩ := BoundedCertificateInit.run input cert
  simp only [Nat.mul_add, Nat.mul_one, h, ↓reduceIte] at hs
  obtain ⟨k, hk, ht⟩ := seq_bounded_reject BoundedCertificateInit.machine ReplayLoop.machine _ _ a (config_eq hs)
  exact ⟨k, by unfold time; omega, congrArg Config.state ht⟩

/-- Total pair contract: the implemented TM computes the existing bounded
verifier, including invalid instances and certificates of arbitrary length. -/
theorem pair_run (input cert : BitString) :
    ∃ k, k ≤ time input.length cert.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state =
        .halted (if boundedVerifier input cert then .accept else .reject) := by
  by_cases hc : cert.length ≤ input.length * input.length + input.length
  · cases hp : InstanceSyntax.parse input with
    | none =>
      obtain ⟨k, hk, ht⟩ := pair_reject input cert (by simp only [hp, Option.isSome_none, Bool.false_eq_true, and_false, not_false_eq_true])
      exact ⟨k, hk, by simpa only [boundedVerifier, certificate_bound, hc, ↓reduceIte, stream_parse, hp, Bool.false_eq_true] using ht⟩
    | some value =>
      obtain ⟨⟨n, M⟩, bits, clock⟩ := value
      obtain ⟨k, hk, ht⟩ := parsed_run input bits cert clock M ((InstanceSyntax.parse_spec input _).mp hp) hc
      exact ⟨k, hk, by simpa only [boundedVerifier, certificate_bound, hc, ↓reduceIte, stream_parse, hp] using ht⟩
  · obtain ⟨k, hk, ht⟩ := pair_reject input cert (by simp only [hc, false_and, not_false_eq_true])
    exact ⟨k, hk, by simpa only [boundedVerifier, certificate_bound, hc, ↓reduceIte, Bool.false_eq_true] using ht⟩

theorem time_bound (size certLength cap : Nat) (hs : size + certLength ≤ cap) :
    time size certLength ≤ rawTime cap := by
  have hi := BoundedCertificateInit.time_bound size certLength cap hs
  have hc := Nat.mul_le_mul_right ((cap + 5) * (cap + 5) * (cap + 5)) (show 1 ≤ cap + 5 by omega)
  have hn : size + 5 ≤ cap + 5 := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn) hn
  simp only [time, rawTime, Nat.mul_assoc, Nat.one_mul] at hi hc hm ⊢
  omega

/-- Short certificates give a quartic bound in the instance length itself,
as well as the unconditional bound in the full raw pair length. -/
theorem short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    time size certLength ≤ rawTime size := by
  have hi := BoundedCertificateInit.short_time size certLength hc
  simp only [time, rawTime, Nat.mul_assoc] at hi ⊢
  omega

theorem short_pair_run (input cert : BitString)
    (hc : cert.length ≤ input.length * input.length + input.length) :
    ∃ k, k ≤ rawTime input.length ∧
      (steps machine (initConfig machine (encodeSD input cert)) k).state =
        .halted (if boundedVerifier input cert then .accept else .reject) := by
  obtain ⟨k, hk, ht⟩ := pair_run input cert
  exact ⟨k, Nat.le_trans hk (short_time input.length cert.length hc), ht⟩

/-- Every binary input has a bounded halting run, with invalid pair syntax
rejected by the real input guard. The bound measures raw input length. -/
theorem total_run (raw : BitString) :
    ∃ k, k ≤ rawTime raw.length ∧
      (steps machine (initConfig machine raw) k).state = .halted (if check raw then .accept else .reject) := by
  cases hp : parseSD raw with
  | none =>
    obtain ⟨a, ha, hs⟩ := BoundedCertificateInit.total_run raw
    simp only [BoundedCertificateInit.check, hp, Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨k, hk, ht⟩ := seq_bounded_reject BoundedCertificateInit.machine ReplayLoop.machine _ _ a (config_eq hs)
    have hb := Nat.mul_le_mul_right ((raw.length + 5) * (raw.length + 5) * (raw.length + 5))
      (show 1 ≤ raw.length + 5 by omega)
    refine ⟨k, ?_, ?_⟩
    · simp only [rawTime, Nat.mul_assoc, Nat.one_mul] at ha hb ⊢; omega
    · simpa only [check, hp, Bool.false_eq_true, ↓reduceIte] using congrArg Config.state ht
  | some pair =>
    obtain ⟨input, cert⟩ := pair
    have he := PairCompact.parse_reconstruct raw input cert hp
    have hl := congrArg List.length he
    rw [encodeSD_length] at hl
    obtain ⟨k, hk, ht⟩ := pair_run input cert
    exact ⟨k, Nat.le_trans hk (time_bound input.length cert.length raw.length (by omega)),
      by simpa only [he, check, hp] using ht⟩

theorem accepts_iff (raw : BitString) : accepts machine raw ↔ check raw = true := by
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

/-- Every intermediate tape, including initialization and replay scratch,
has polynomial span on every raw input. -/
theorem total_space (raw : BitString) :
    ∃ k, k ≤ rawTime raw.length ∧
      (steps machine (initConfig machine raw) k).state = .halted (if check raw then .accept else .reject) ∧
      ∀ j, j ≤ k → tapeSpan (steps machine (initConfig machine raw) j).tape ≤
        raw.length + 1 + rawTime raw.length := by
  obtain ⟨k, hk, ht⟩ := total_run raw
  refine ⟨k, hk, ht, ?_⟩
  intro j hj
  have hs := steps_span machine (initConfig machine raw) j
  have hi : tapeSpan (initTape raw) ≤ raw.length + 1 := by
    cases raw <;> simp only [initTape, tapeSpan, List.length_nil, List.length_cons, List.length_map] <;> omega
  change tapeSpan (steps machine (initConfig machine raw) j).tape ≤ tapeSpan (initTape raw) + j at hs
  omega

theorem accepts_pair (input cert : BitString) :
    accepts machine (encodeSD input cert) ↔ boundedVerifier input cert = true := by
  rw [accepts_iff, check, decode_encodeSD]

def timePolynomial : Polynomial := [96753125, 77402500, 23220750, 3096100, 154805]

theorem timePolynomial_eval (size : Nat) : Polynomial.eval timePolynomial size = rawTime size := by
  simp only [timePolynomial, rawTime, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero,
    Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem polynomial_time : polyTime machine := by
  refine ⟨timePolynomial, ?_⟩
  intro raw
  obtain ⟨k, hk, ht⟩ := total_run raw
  have hh : (steps machine (initConfig machine raw) k).IsHalted := ⟨_, ht⟩
  change (steps machine (initConfig machine raw) (Polynomial.eval timePolynomial raw.length)).IsHalted
  rw [timePolynomial_eval, show rawTime raw.length = k + (rawTime raw.length - k) by omega,
    steps_add, steps_of_halted hh]
  exact hh

/-- The canonical binary language now has an actual polynomial-time TM
verifier with the already proved uniform quadratic certificate bound. -/
theorem language_inNP_verifier_sd : inNP_verifier_sd language := by
  refine ⟨3633, machine, [0, 1, 1], polynomial_time, ?_⟩
  intro input
  rw [language_iff_boundedVerifier]
  constructor
  · rintro ⟨cert, hc⟩
    exact ⟨cert, (boundedVerifier_spec input cert).mp hc |>.1, (accepts_pair input cert).mpr hc⟩
  · rintro ⟨cert, _, hc⟩
    exact ⟨cert, (accepts_pair input cert).mp hc⟩

end PNP.Complexity.UniversalVerifier
