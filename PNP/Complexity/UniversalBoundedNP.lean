import PNP.Complexity.BoundedAcceptance
import PNP.PrefixCode
import PNP.TM.EncodingSoundness

/-!
# A concrete binary language for universal bounded NTM acceptance

The parser checks state bounds, transition destinations, and the number of
transition-table rows. Machine descriptions, inputs, and clocks have proved
self-delimiting round trips; the clock is unary. Malformed complete inputs are
rejected. The language has an executable exhaustive decider, and every existing
NP language has a correctness-preserving padding map of polynomial OUTPUT SIZE.

The uniform polynomial-time verifier and actual NP-membership endpoint are
proved in the later `UniversalVerifier` and `UniversalNP` modules. The later
`UniversalPadding` module supplies the padding transducer, proves its
fresh-tape output and polynomial time, and establishes NP completeness.
The output-size theorem in this module alone does not supply that reduction.
-/

namespace PNP.Complexity.UniversalBoundedNP

open PNP.Strings PNP.TM PNP.TM.Encoding PNP.Problems

def transitionCode (n : Nat) : PrefixCode (Transition n) where
  encode tr := PrefixCode.encodeNat (encodeTransition tr)
  parse bits := do
    let (code, rest) ← PrefixCode.parseNat bits
    let tr ← decodeTransition n code
    pure (tr, rest)
  roundtrip tr suffix := by
    simp [PrefixCode.parseNat_encodeNat, encodeTransition_decode]
  reconstruct input tr suffix h := by
    obtain ⟨⟨code, rest⟩, hc, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨decoded, hd, heq⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj heq
    rw [decodeTransition_encode hd, PrefixCode.parseNat_reconstruct input code suffix hc]

abbrev Row (n : Nat) := List (Transition n) × List (Transition n) ×
  List (Transition n) × List (Transition n)

def rowCode (n : Nat) : PrefixCode (Row n) :=
  let c := (transitionCode n).list
  c.prod (c.prod (c.prod c))

def rowOf (M : EffNTM n) (q : Fin n) : Row n :=
  (M.choices q .zero, M.choices q .one, M.choices q .blank, M.choices q .mark)

def Row.get (row : Row n) : Symbol → List (Transition n)
  | .zero => row.1
  | .one => row.2.1
  | .blank => row.2.2.1
  | .mark => row.2.2.2

def fromRows (start : Fin n) (rows : List (Row n)) (hlen : rows.length = n) : EffNTM n where
  start := start
  choices q s := (rows[q.val]'(by omega)).get s

theorem fromRows_rowOf (M : EffNTM n) :
    fromRows M.start (List.ofFn (rowOf M)) List.length_ofFn = M := by
  cases M with
  | mk choices start =>
      unfold fromRows
      congr
      funext q s
      simp only [List.getElem_ofFn, rowOf]
      cases s <;> rfl

theorem rowOf_fromRows (start : Fin n) (rows : List (Row n)) (hlen : rows.length = n) :
    List.ofFn (rowOf (fromRows start rows hlen)) = rows := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp only [List.getElem_ofFn, rowOf, fromRows, Row.get]

def encodeMachine : (Σ n, EffNTM n) → BitString
  | ⟨n, M⟩ => PrefixCode.encodeNat n ++ PrefixCode.encodeNat M.start.val ++
      (rowCode n).list.encode (List.ofFn (rowOf M))

def parseMachine (bits : BitString) : Option ((Σ n, EffNTM n) × BitString) := do
  let (n, rest) ← PrefixCode.parseNat bits
  let (start, rest) ← PrefixCode.parseNat rest
  if hs : start < n then
    let (rows, tail) ← (rowCode n).list.parse rest
    if hlen : rows.length = n then
      some (⟨n, fromRows ⟨start, hs⟩ rows hlen⟩, tail)
    else none
  else none

theorem parseMachine_encodeMachine (M : Σ n, EffNTM n) (suffix : BitString) :
    parseMachine (encodeMachine M ++ suffix) = some (M, suffix) := by
  obtain ⟨n, M⟩ := M
  simp [encodeMachine, List.append_assoc, parseMachine,
    PrefixCode.parseNat_encodeNat, M.start.isLt, PrefixCode.roundtrip, fromRows_rowOf]

theorem parseMachine_reconstruct (input : BitString) (M : Σ n, EffNTM n)
    (suffix : BitString) (h : parseMachine input = some (M, suffix)) :
    encodeMachine M ++ suffix = input := by
  obtain ⟨⟨n, rest⟩, hn, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨start, table⟩, hs, ht⟩ := Option.bind_eq_some_iff.mp ht
  dsimp only at ht
  split at ht
  next hstart =>
    obtain ⟨⟨rows, tail⟩, hr, ht⟩ := Option.bind_eq_some_iff.mp ht
    dsimp only at ht
    split at ht
    next hlen =>
      cases Option.some.inj ht
      simp only [encodeMachine, rowOf_fromRows]
      simp only [fromRows, List.append_assoc]
      rw [(rowCode n).list.reconstruct table rows suffix hr,
        PrefixCode.parseNat_reconstruct rest start table hs,
        PrefixCode.parseNat_reconstruct input n rest hn]
    next => contradiction
  next => contradiction

def machineCode : PrefixCode (Σ n, EffNTM n) :=
  ⟨encodeMachine, parseMachine, parseMachine_encodeMachine, parseMachine_reconstruct⟩

abbrev Instance := (Σ n, EffNTM n) × BitString × Nat

def instanceCode : PrefixCode Instance := machineCode.prod (PrefixCode.bits.prod PrefixCode.nat)

/-- Reject malformed encodings and unconsumed suffixes. Exhaustive search makes
    this a total computable Boolean function, with no asserted polynomial time. -/
def decide (bits : BitString) : Bool :=
  match instanceCode.parse bits with
  | some ((⟨_, M⟩, input, clock), []) => M.acceptsWithin input clock
  | _ => false

def language : Language := fun bits => decide bits = true

theorem decide_encode (M : EffNTM n) (input : BitString) (clock : Nat) :
    decide (instanceCode.encode (⟨n, M⟩, input, clock)) = M.acceptsWithin input clock := by
  have h := instanceCode.roundtrip (⟨n, M⟩, input, clock) []
  simp only [List.append_nil] at h
  simp [decide, h]

theorem language_encode_iff (M : EffNTM n) (input : BitString) (clock : Nat) :
    language (instanceCode.encode (⟨n, M⟩, input, clock)) ↔
      ∃ k, k ≤ clock ∧ ∃ c, EffNTM.reachIn M (EffNTM.initConfig M input) c k ∧
        c.state = .halted .accept := by
  rw [language, decide_encode, EffNTM.acceptsWithin_iff_bounded]

theorem instance_encode_length (M : EffNTM n) (input : BitString) (clock : Nat) :
    (instanceCode.encode (⟨n, M⟩, input, clock)).length =
      (encodeMachine ⟨n, M⟩).length + 2 * input.length + clock + 2 := by
  simp [instanceCode, PrefixCode.prod, machineCode, PrefixCode.nat,
    PrefixCode.bits_encode_length, PrefixCode.encodeNat_length]
  omega

def padding (M : EffNTM n) (p : Polynomial) (input : BitString) : BitString :=
  instanceCode.encode (⟨n, M⟩, input, Polynomial.eval p input.length)

theorem padding_length (M : EffNTM n) (p : Polynomial) :
    ∃ q : Polynomial, ∀ input, (padding M p input).length = Polynomial.eval q input.length := by
  refine ⟨Polynomial.add [(encodeMachine ⟨n, M⟩).length + 2, 2] p, ?_⟩
  intro input
  simp [padding, instance_encode_length, Polynomial.eval_add, Polynomial.eval]
  omega

/-- A real semantic connection to the existing class NP, with a proved
    polynomial output-size bound. Runtime verification of this specific
    padding function remains necessary before naming it a Karp reduction. -/
theorem inNP_has_padding {L : Language} (h : inNP L) :
    ∃ n, ∃ M : EffNTM n, ∃ p q : Polynomial,
      (∀ input, language (padding M p input) ↔ L input) ∧
      (∀ input, (padding M p input).length = Polynomial.eval q input.length) := by
  obtain ⟨n, M, p, hM⟩ := inNP_has_bounded_test h
  obtain ⟨q, hq⟩ := padding_length M p
  refine ⟨n, M, p, q, ?_, hq⟩
  intro input
  simpa [language, padding, decide_encode] using hM input

end PNP.Complexity.UniversalBoundedNP
