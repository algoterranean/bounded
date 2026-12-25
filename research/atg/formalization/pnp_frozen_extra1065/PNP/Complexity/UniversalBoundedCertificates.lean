import PNP.Complexity.UniversalBoundedNP

/-!
# Short certificates for universal bounded-acceptance inputs

Choice sequences use the existing self-delimiting unary certificate encoding.
Unlike the old fixed-machine verifier bound, the estimate here includes the
machine description as part of the input: a certificate needs at most N(N+1)
bits for every accepted input of length N. Successful parsing reconstructs the
input exactly, so the estimate applies to arbitrary binary strings.

The replay checker below is executable Lean code. A TM implementation with a
polynomial runtime proof is still required to establish membership in `inNP`.
-/

namespace PNP.Complexity.UniversalBoundedNP

open PNP.Strings PNP.TM

theorem choices_length_le_row (M : EffNTM n) (q : Fin n) (s : Symbol) :
    (M.choices q s).length ≤ ((rowCode n).encode (rowOf M q)).length := by
  have hz := PrefixCode.list_length_le_encode (transitionCode n) (M.choices q .zero)
  have ho := PrefixCode.list_length_le_encode (transitionCode n) (M.choices q .one)
  have hb := PrefixCode.list_length_le_encode (transitionCode n) (M.choices q .blank)
  have hm := PrefixCode.list_length_le_encode (transitionCode n) (M.choices q .mark)
  simp only [rowCode, PrefixCode.prod, rowOf, List.length_append]
  cases s <;> omega

theorem choices_length_le_description (M : EffNTM n) (q : Fin n) (s : Symbol) :
    (M.choices q s).length ≤ (encodeMachine ⟨n, M⟩).length := by
  have hrow := choices_length_le_row M q s
  have htable := PrefixCode.item_length_le_list_encode (rowCode n)
    (List.mem_ofFn.mpr ⟨q, rfl⟩ : rowOf M q ∈ List.ofFn (rowOf M))
  simp only [encodeMachine, List.length_append]
  omega

/-- Check the certificate's own length in steps before replaying it. Invalid
    transition choices lead to rejection under the existing replay semantics. -/
def verify (M : EffNTM n) (input : BitString) (clock : Nat) (certificate : BitString) : Bool :=
  let cs := decodeChoiceSeq certificate
  Decidable.decide (cs.length ≤ clock) && (M.runChoices (M.initConfig input) cs).state.isAccept

private theorem state_accept_iff (s : MachineState n) :
    s.isAccept = true ↔ s = .halted .accept := by
  cases s with
  | running _ => simp [MachineState.isAccept]
  | halted h => cases h <;> simp [MachineState.isAccept]

theorem verify_sound (M : EffNTM n) (input : BitString) (clock : Nat) (certificate : BitString)
    (h : verify M input clock certificate = true) : M.acceptsWithin input clock = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, state_accept_iff] at h
  exact (M.acceptsWithin_iff_bounded input clock).mpr
    ⟨(decodeChoiceSeq certificate).length, h.1, _,
      M.runChoices_reachIn_length _ _ h.2, h.2⟩

theorem verify_complete (M : EffNTM n) (input : BitString) (clock : Nat)
    (h : M.acceptsWithin input clock = true) :
    ∃ certificate : BitString,
      certificate.length ≤ ((encodeMachine ⟨n, M⟩).length + 1) * clock ∧
      verify M input clock certificate = true := by
  obtain ⟨c, hc, ha⟩ := (M.acceptsWithin_iff_exact input clock).mp h
  obtain ⟨cs, heq, hlen, hidx⟩ := M.reach_imp_runChoices
    (encodeMachine ⟨n, M⟩).length (choices_length_le_description M)
    clock (M.initConfig input) c hc
  refine ⟨encodeChoiceSeq cs, ?_, ?_⟩
  · have hbits := encodeChoiceSeq_length_le cs (encodeMachine ⟨n, M⟩).length
      (fun i hi => Nat.le_of_lt (hidx i hi))
    exact Nat.le_trans hbits (Nat.mul_le_mul_left _ hlen)
  · simp only [verify, decode_encode_choiceSeq, Bool.and_eq_true, decide_eq_true_eq,
      state_accept_iff]
    exact ⟨hlen, by rw [heq]; exact ha⟩

/-- One fixed quadratic certificate bound, independent of the encoded machine.
    This is an output-length theorem, not a runtime assertion about `verify`. -/
theorem language_encode_iff_short_certificate (M : EffNTM n) (input : BitString) (clock : Nat) :
    language (instanceCode.encode (⟨n, M⟩, input, clock)) ↔
      ∃ certificate : BitString,
        certificate.length ≤ Polynomial.eval [0, 1, 1]
          (instanceCode.encode (⟨n, M⟩, input, clock)).length ∧
        verify M input clock certificate = true := by
  rw [language, decide_encode]
  constructor
  · intro h
    obtain ⟨cert, hlen, hv⟩ := verify_complete M input clock h
    refine ⟨cert, Nat.le_trans hlen ?_, hv⟩
    let N := (instanceCode.encode (⟨n, M⟩, input, clock)).length
    have hsize := instance_encode_length M input clock
    have hdesc : (encodeMachine ⟨n, M⟩).length + 1 ≤ N + 1 := by dsimp [N]; omega
    have hclock : clock ≤ N := by dsimp [N]; omega
    have hm := Nat.mul_le_mul hdesc hclock
    simpa [N, Polynomial.eval, Nat.add_mul, Nat.mul_comm, Nat.add_comm] using hm
  · rintro ⟨cert, _, hv⟩
    exact verify_sound M input clock cert hv

/-- Uniform checker on raw binary inputs. Both malformed descriptions and
    unconsumed suffixes are rejected before a choice sequence is replayed. -/
def verifyEncoded (input certificate : BitString) : Bool :=
  match instanceCode.parse input with
  | some ((⟨_, M⟩, word, clock), []) => verify M word clock certificate
  | _ => false

theorem verifyEncoded_encode (M : EffNTM n) (word : BitString) (clock : Nat)
    (certificate : BitString) :
    verifyEncoded (instanceCode.encode (⟨n, M⟩, word, clock)) certificate =
      verify M word clock certificate := by
  have h := instanceCode.roundtrip (⟨n, M⟩, word, clock) []
  simp only [List.append_nil] at h
  simp [verifyEncoded, h]

theorem verifyEncoded_sound (input certificate : BitString)
    (h : verifyEncoded input certificate = true) : language input := by
  unfold verifyEncoded at h
  split at h
  next n M word clock hp =>
    exact (show decide input = true from by
      simp only [decide, hp]
      exact verify_sound M word clock certificate h)
  next => contradiction

/-- A single polynomial certificate bound for the actual binary language,
    including all accepted raw inputs. No runtime or `inNP` assumption occurs. -/
theorem language_iff_short_certificate (input : BitString) :
    language input ↔ ∃ certificate : BitString,
      certificate.length ≤ Polynomial.eval [0, 1, 1] input.length ∧
      verifyEncoded input certificate = true := by
  constructor
  · intro h
    unfold language decide at h
    split at h
    next n M word clock hp =>
      have heq := instanceCode.reconstruct input (⟨n, M⟩, word, clock) [] hp
      simp only [List.append_nil] at heq
      rw [← heq]
      obtain ⟨cert, hlen, hv⟩ :=
        (language_encode_iff_short_certificate M word clock).mp
          (by simpa [language, decide_encode] using h)
      exact ⟨cert, hlen, by simpa [verifyEncoded_encode] using hv⟩
    next => contradiction
  · rintro ⟨cert, _, hv⟩
    exact verifyEncoded_sound input cert hv

end PNP.Complexity.UniversalBoundedNP
