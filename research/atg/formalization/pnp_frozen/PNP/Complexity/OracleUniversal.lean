import PNP.Complexity.OracleMachine
import PNP.TM.InputCoding

/-! The universal oracle-verifier language. An instance is a self-delimiting
pair whose header codes `pair (pair v xcode) s`: `v` codes an oracle verifier,
`xcode` the input word, and `s` the certificate length and step bound; the
second component of the pair is padding. The instance is accepted relative
to `O` iff it is well padded (`2|x| + 2s + 3 ≤ |z|`) and some certificate of
length `s` makes the verifier accept the self-delimiting pair of input and
certificate within `s` steps with oracle `O`. Because every tape queried by
such a run is shorter than the instance, the language depends on the oracle
only below the instance length (`decideU_congr`). The one-query machine
`queryMachine` (ask about the whole tape, then halt on the answer) serves
both as the verifier of the separation instances and as the decider of the
collapse oracle. -/
namespace PNP.Complexity.Oracle

open PNP.Strings PNP.TM PNP.TM.Encoding PNP.Complexity

/-! ### Instances -/

structure UInstance where
  verifier : Nat
  input : BitString
  bound : Nat

def parseU (z : BitString) : Option UInstance :=
  match parseSD z with
  | some (header, _) =>
      let (vx, s) := unpairCode (wordCode header)
      let (v, xcode) := unpairCode vx
      some ⟨v, wordDecode xcode, s⟩
  | none => none

def headerWord (v xcode s : Nat) : BitString := wordDecode (pairCode (pairCode v xcode) s)

def instanceWord (v xcode s padLength : Nat) : BitString :=
  encodeSD (headerWord v xcode s) (List.replicate padLength false)

theorem parseU_instanceWord (v xcode s padLength : Nat) :
    parseU (instanceWord v xcode s padLength) = some ⟨v, wordDecode xcode, s⟩ := by
  simp [parseU, instanceWord, decode_encodeSD, headerWord, wordCode_decode, unpairCode_pairCode]

theorem instanceWord_length (v xcode s padLength : Nat) :
    (instanceWord v xcode s padLength).length = 2 * (headerWord v xcode s).length + 2 + padLength := by
  simp [instanceWord, encodeSD_length]

/-! ### Certificates -/

def stringsOfLength : Nat → List BitString
  | 0 => [[]]
  | n + 1 => (stringsOfLength n).map (false :: ·) ++ (stringsOfLength n).map (true :: ·)

theorem mem_stringsOfLength (w : BitString) : ∀ n, w ∈ stringsOfLength n ↔ w.length = n
  | 0 => by
      cases w with
      | nil => simp [stringsOfLength]
      | cons b rest => simp [stringsOfLength]
  | n + 1 => by
      cases w with
      | nil => simp [stringsOfLength]
      | cons b rest =>
          cases b <;> simp [stringsOfLength, List.mem_map, mem_stringsOfLength rest n]

theorem stringsOfLength_length : ∀ n, (stringsOfLength n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [stringsOfLength, List.length_append, List.length_map, stringsOfLength_length n]
      rw [Nat.pow_succ]
      omega

/-! ### The language -/

/-- The verifier run on the self-delimiting pair of input and certificate. -/
def verifierAccepts (O : Nat → Bool) (V : OracleTM n) (x w : BitString) (s : Nat) : Bool :=
  (stepsO O V (initConfig V.tm (encodeSD x w)) s).state.isAccept

/-- ⭐ The universal oracle-verifier language relative to `O`. -/
def decideU (O : Nat → Bool) (z : BitString) : Bool :=
  match parseU z with
  | some i =>
      match decodeOracleTM i.verifier with
      | some V =>
          decide (2 * i.input.length + 2 * i.bound + 3 ≤ z.length) &&
            (stringsOfLength i.bound).any (fun w => verifierAccepts O V.2 i.input w i.bound)
      | none => false
  | none => false

theorem decideU_iff (O : Nat → Bool) (z : BitString) :
    decideU O z = true ↔
      ∃ i, parseU z = some i ∧ ∃ V : Σ n, OracleTM n, decodeOracleTM i.verifier = some V ∧
        2 * i.input.length + 2 * i.bound + 3 ≤ z.length ∧
        ∃ w, w.length = i.bound ∧ verifierAccepts O V.2 i.input w i.bound = true := by
  unfold decideU
  cases hp : parseU z with
  | none => simp
  | some i =>
      dsimp only
      cases hv : decodeOracleTM i.verifier with
      | none => simp [hv]
      | some V =>
          simp only [hv, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, mem_stringsOfLength,
            Option.some.injEq, exists_eq_left']

theorem verifierAccepts_congr {O O' : Nat → Bool} (V : OracleTM n) (x w : BitString) (s : Nat)
    (h : ∀ t : Tape, tapeLength t < 2 * x.length + 2 + w.length + 1 + s →
      O (tapeCode t) = O' (tapeCode t)) :
    verifierAccepts O V x w s = verifierAccepts O' V x w s := by
  unfold verifierAccepts
  rw [stepsO_congr V _ s]
  intro c hc
  obtain ⟨t, rfl, ht⟩ := queriesO_short O V _ s c hc
  apply h
  have hinit : tapeLength (initConfig V.tm (encodeSD x w)).tape ≤ (encodeSD x w).length + 1 :=
    tapeLength_initTape _
  rw [encodeSD_length] at hinit
  omega

/-- ⭐ Locality: the language depends on the oracle only at tapes shorter
than the instance. -/
theorem decideU_congr {O O' : Nat → Bool} (z : BitString)
    (h : ∀ t : Tape, tapeLength t < z.length → O (tapeCode t) = O' (tapeCode t)) :
    decideU O z = decideU O' z := by
  unfold decideU
  cases parseU z with
  | none => rfl
  | some i =>
      dsimp only
      cases decodeOracleTM i.verifier with
      | none => rfl
      | some V =>
          dsimp only
          by_cases hc : 2 * i.input.length + 2 * i.bound + 3 ≤ z.length
          · simp only [decide_eq_true hc, Bool.true_and]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, mem_stringsOfLength]
            constructor
            · rintro ⟨w, hw, hacc⟩
              refine ⟨w, hw, ?_⟩
              rw [← verifierAccepts_congr V.2 i.input w i.bound (fun t ht => h t (by omega))]
              exact hacc
            · rintro ⟨w, hw, hacc⟩
              refine ⟨w, hw, ?_⟩
              rw [verifierAccepts_congr V.2 i.input w i.bound (fun t ht => h t (by omega))]
              exact hacc
          · simp only [decide_eq_false hc, Bool.false_and]

/-! ### The one-query machine -/

/-- Ask the oracle about the whole tape, then accept iff the answer is `one`. -/
def queryMachine : OracleTM 1 where
  tm :=
    { start := ⟨0, by omega⟩
      transition := fun _ s =>
        { nextState := if s = Symbol.one then .halted .accept else .halted .reject
          write := s
          move := .stay } }
  query := fun _ => true

theorem stepO_halted (O : Nat → Bool) (M : OracleTM n) (c : Config n) (h : HaltState)
    (hc : c.state = .halted h) : stepO O M c = c := by
  unfold stepO
  rw [hc]

theorem stepsO_halted (O : Nat → Bool) (M : OracleTM n) (c : Config n) (h : HaltState)
    (hc : c.state = .halted h) : ∀ k, stepsO O M c k = c
  | 0 => rfl
  | k + 1 => by
      show stepO O M (stepsO O M c k) = c
      rw [stepsO_halted O M c h hc k, stepO_halted O M c h hc]

theorem queryMachine_step (O : Nat → Bool) (z : BitString) :
    (stepO O queryMachine (initConfig queryMachine.tm z)).state =
      .halted (if O (tapeCode (initTape z)) then .accept else .reject) := by
  cases hb : O (tapeCode (initTape z)) <;>
    simp [stepO, initConfig, queryMachine, step, answerSymbol, hb, Tape.write, Tape.read]

theorem queryMachine_run (O : Nat → Bool) (z : BitString) : ∀ k, 1 ≤ k →
    (stepsO O queryMachine (initConfig queryMachine.tm z) k).state =
      .halted (if O (tapeCode (initTape z)) then .accept else .reject)
  | 0, h => absurd h (by omega)
  | 1, _ => queryMachine_step O z
  | k + 2, _ => by
      show (stepO O queryMachine (stepsO O queryMachine (initConfig queryMachine.tm z) (k + 1))).state = _
      rw [stepO_halted O queryMachine _ _ (queryMachine_run O z (k + 1) (by omega))]
      exact queryMachine_run O z (k + 1) (by omega)

/-- The verifier reading of the one-query machine: it accepts a pair iff the
initial tape of the pair is in the oracle. -/
theorem verifierAccepts_queryMachine (O : Nat → Bool) (x w : BitString) (s : Nat) (hs : 1 ≤ s) :
    verifierAccepts O queryMachine x w s = O (tapeCode (initTape (encodeSD x w))) := by
  unfold verifierAccepts
  rw [queryMachine_run O _ s hs]
  cases O (tapeCode (initTape (encodeSD x w))) <;> rfl

/-- The decider reading: with clock `1` it agrees with a test exactly when
the oracle answers the test on initial tapes. -/
def queryProgram : OProgram := (⟨1, queryMachine⟩, [1])

theorem queryProgram_agrees (O : Nat → Bool) (test : BitString → Bool) (z : BitString)
    (h : O (tapeCode (initTape z)) = test z) : agreesAtO O test queryProgram z = true := by
  unfold agreesAtO runStateO queryProgram
  simp only [Polynomial.eval, Nat.mul_zero, Nat.add_zero]
  rw [queryMachine_run O z 1 (Nat.le_refl _), h]
  cases test z <;> rfl

end PNP.Complexity.Oracle
