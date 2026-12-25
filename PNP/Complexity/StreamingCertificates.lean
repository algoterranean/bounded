import PNP.Complexity.UniversalBoundedCertificates

/-!
# Streaming certificate replay with explicit work counts

The checker consumes the certificate once, keeping a unary choice accumulator
and a decreasing step budget. It does not materialize a list of all choices.
Its result records certificate bits inspected and calls to `choiceStep`.
These counts are proved on rejecting as well as accepting inputs.

They are operation counts for this interpreter, not TM step counts. In
particular, the cost of implementing the input-dependent transition lookup
and parsing on tape remains a separate simulation obligation.
-/

namespace PNP.Complexity.UniversalBoundedNP

open PNP.Strings PNP.TM

structure ReplayResult (n : Nat) where
  final : Option (Config n)
  inspected : Nat
  replayed : Nat

/-- `none` means too many terminated choices. An unfinished final unary block
    is ignored, matching the established certificate decoder exactly. -/
def replayStream (M : EffNTM n) (c : Config n) (fuel pending : Nat) :
    BitString → ReplayResult n
  | [] => ⟨some c, 0, 0⟩
  | true :: rest =>
      let r := replayStream M c fuel (pending + 1) rest
      { r with inspected := r.inspected + 1 }
  | false :: rest =>
      match fuel with
      | 0 => ⟨none, 1, 0⟩
      | fuel + 1 =>
          let r := replayStream M (M.choiceStep c pending) fuel 0 rest
          { r with inspected := r.inspected + 1, replayed := r.replayed + 1 }

theorem replayStream_final (M : EffNTM n) (c : Config n) (fuel pending : Nat)
    (certificate : BitString) :
    (replayStream M c fuel pending certificate).final =
      if (decodeAux certificate pending).length ≤ fuel then
        some (M.runChoices c (decodeAux certificate pending)) else none := by
  induction certificate generalizing c fuel pending with
  | nil => simp [replayStream, decodeAux]
  | cons bit rest ih =>
      cases bit with
      | true => simpa [replayStream, decodeAux] using ih c fuel (pending + 1)
      | false =>
          cases fuel with
          | zero => simp [replayStream, decodeAux]
          | succ fuel => simpa [replayStream, decodeAux] using ih (M.choiceStep c pending) fuel 0

/-- No branch inspects a certificate cell twice or exceeds the clock in
    replay calls. This includes malformed indices and overlong certificates. -/
theorem replayStream_work (M : EffNTM n) (c : Config n) (fuel pending : Nat)
    (certificate : BitString) :
    (replayStream M c fuel pending certificate).inspected ≤ certificate.length ∧
    (replayStream M c fuel pending certificate).replayed ≤ fuel := by
  induction certificate generalizing c fuel pending with
  | nil => simp [replayStream]
  | cons bit rest ih =>
      cases bit with
      | true =>
          have h := ih c fuel (pending + 1)
          simp only [replayStream, List.length_cons]
          omega
      | false =>
          cases fuel with
          | zero => simp [replayStream]
          | succ fuel =>
              have h := ih (M.choiceStep c pending) fuel 0
              simp only [replayStream, List.length_cons]
              omega

def ReplayResult.accepts (r : ReplayResult n) : Bool :=
  match r.final with
  | some c => c.state.isAccept
  | none => false

def verifyStream (M : EffNTM n) (input : BitString) (clock : Nat)
    (certificate : BitString) : Bool :=
  (replayStream M (M.initConfig input) clock 0 certificate).accepts

theorem verifyStream_eq_verify (M : EffNTM n) (input : BitString) (clock : Nat)
    (certificate : BitString) : verifyStream M input clock certificate =
      verify M input clock certificate := by
  unfold verifyStream ReplayResult.accepts
  rw [replayStream_final]
  by_cases h : (decodeAux certificate 0).length ≤ clock
  · simp [h, verify, decodeChoiceSeq]
  · simp [h, verify, decodeChoiceSeq]

def verifyStreamEncoded (input certificate : BitString) : Bool :=
  match instanceCode.parse input with
  | some ((⟨_, M⟩, word, clock), []) => verifyStream M word clock certificate
  | _ => false

theorem verifyStreamEncoded_eq (input certificate : BitString) :
    verifyStreamEncoded input certificate = verifyEncoded input certificate := by
  simp only [verifyStreamEncoded, verifyStream_eq_verify, verifyEncoded]
  rfl

/-- Enforce the uniform certificate-size bound in the executable checker.
    Checking this guard still requires reading the certificate length. -/
def boundedVerifier (input certificate : BitString) : Bool :=
  if certificate.length ≤ Polynomial.eval [0, 1, 1] input.length then
    verifyStreamEncoded input certificate else false

theorem boundedVerifier_spec (input certificate : BitString) :
    boundedVerifier input certificate = true ↔
      certificate.length ≤ Polynomial.eval [0, 1, 1] input.length ∧
      verifyEncoded input certificate = true := by
  by_cases h : certificate.length ≤ Polynomial.eval [0, 1, 1] input.length
  · simp [boundedVerifier, h, verifyStreamEncoded_eq]
  · simp [boundedVerifier, h]

theorem language_iff_boundedVerifier (input : BitString) :
    language input ↔ ∃ certificate, boundedVerifier input certificate = true := by
  simp only [boundedVerifier_spec]
  exact language_iff_short_certificate input

/-- On any successfully parsed complete input, every replay invocation is
    bounded by the *raw input length*. No machine-dependent constant occurs. -/
theorem parsed_replay_work {input : BitString} {n : Nat} {M : EffNTM n}
    {word : BitString} {clock : Nat}
    (hparse : instanceCode.parse input = some ((⟨n, M⟩, word, clock), []))
    (certificate : BitString) :
    (replayStream M (M.initConfig word) clock 0 certificate).inspected ≤ certificate.length ∧
    (replayStream M (M.initConfig word) clock 0 certificate).replayed ≤ input.length := by
  have h := replayStream_work M (M.initConfig word) clock 0 certificate
  have hsize := instanceCode.parsed_length hparse
  rw [instance_encode_length] at hsize
  exact ⟨h.1, Nat.le_trans h.2 (by simp only [List.length_nil] at hsize; omega)⟩

end PNP.Complexity.UniversalBoundedNP
