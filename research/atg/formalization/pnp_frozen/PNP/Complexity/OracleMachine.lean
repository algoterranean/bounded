import PNP.TM.ConfigurationCoding
import PNP.Complexity.ClockedCorrectness

/-! Oracle Turing machines that query their whole tape. An `OracleTM` is a
deterministic machine with a set of query states; in a query state the
oracle's answer about the coded current tape is written into the head cell
(`one` for yes, `zero` for no) before the ordinary transition fires. Runs
depend on the oracle only at the tapes they query (locality), at most one
per step, and each step lengthens the tape by at most one cell. Oracle
programs pair such a machine with a polynomial clock and are coded as
natural numbers with a decoder that succeeds on every encoded program. -/
namespace PNP.Complexity.Oracle

open PNP.Strings PNP.TM PNP.TM.Encoding PNP.Complexity

/-- An oracle machine: a machine together with its query states. -/
structure OracleTM (n : Nat) where
  tm : TM n
  query : Fin n → Bool

/-- The number of cells of the finite tape representation. -/
def tapeLength (t : Tape) : Nat := t.left.length + t.right.length + 1

/-- The oracle's answer as a tape symbol. -/
def answerSymbol (b : Bool) : Symbol := if b then .one else .zero

/-- The queried code of a configuration, if its state is a query state. -/
def queryAt (M : OracleTM n) (c : Config n) : List Nat :=
  match c.state with
  | .running q => if M.query q then [tapeCode c.tape] else []
  | .halted _ => []

/-- One step with oracle `O` on tape codes. -/
def stepO (O : Nat → Bool) (M : OracleTM n) (c : Config n) : Config n :=
  match c.state with
  | .halted _ => c
  | .running q =>
      if M.query q then
        step M.tm { state := c.state, tape := c.tape.write (answerSymbol (O (tapeCode c.tape))) }
      else step M.tm c

def stepsO (O : Nat → Bool) (M : OracleTM n) (c : Config n) : Nat → Config n
  | 0 => c
  | k + 1 => stepO O M (stepsO O M c k)

@[simp] theorem stepsO_zero (O : Nat → Bool) (M : OracleTM n) (c : Config n) : stepsO O M c 0 = c := rfl

@[simp] theorem stepsO_succ (O : Nat → Bool) (M : OracleTM n) (c : Config n) (k : Nat) :
    stepsO O M c (k + 1) = stepO O M (stepsO O M c k) := rfl

/-- The codes queried during the first `k` steps. -/
def queriesO (O : Nat → Bool) (M : OracleTM n) (c : Config n) : Nat → List Nat
  | 0 => []
  | k + 1 => queriesO O M c k ++ queryAt M (stepsO O M c k)

theorem queryAt_length (M : OracleTM n) (c : Config n) : (queryAt M c).length ≤ 1 := by
  unfold queryAt
  cases c.state with
  | halted _ => exact Nat.zero_le _
  | running q =>
      by_cases h : M.query q = true
      · simp [h]
      · simp [h]

theorem queriesO_length (O : Nat → Bool) (M : OracleTM n) (c : Config n) :
    ∀ k, (queriesO O M c k).length ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
      show (queriesO O M c k ++ queryAt M (stepsO O M c k)).length ≤ k + 1
      rw [List.length_append]
      have := queriesO_length O M c k
      have := queryAt_length M (stepsO O M c k)
      omega

/-- A step depends on the oracle only at the code it queries. -/
theorem stepO_congr {O O' : Nat → Bool} (M : OracleTM n) (c : Config n)
    (h : ∀ x ∈ queryAt M c, O x = O' x) : stepO O M c = stepO O' M c := by
  unfold stepO queryAt at *
  cases hs : c.state with
  | halted _ => rfl
  | running q =>
      rw [hs] at h
      by_cases hq : M.query q = true
      · simp only [hq, if_true] at h ⊢
        rw [h (tapeCode c.tape) (List.mem_singleton.mpr rfl)]
      · simp only [hq]
        rfl

/-- ⭐ Locality: a run depends on the oracle only at the codes it queried. -/
theorem stepsO_congr {O O' : Nat → Bool} (M : OracleTM n) (c : Config n) :
    ∀ k, (∀ x ∈ queriesO O M c k, O x = O' x) → stepsO O M c k = stepsO O' M c k
  | 0, _ => rfl
  | k + 1, h => by
      have hk : ∀ x ∈ queriesO O M c k, O x = O' x := fun x hx =>
        h x (by show x ∈ queriesO O M c k ++ _; exact List.mem_append_left _ hx)
      have hq : ∀ x ∈ queryAt M (stepsO O M c k), O x = O' x := fun x hx =>
        h x (by show x ∈ queriesO O M c k ++ _; exact List.mem_append_right _ hx)
      show stepO O M (stepsO O M c k) = stepO O' M (stepsO O' M c k)
      rw [← stepsO_congr M c k hk]
      exact stepO_congr M _ hq

/-! ### Tape growth -/

theorem tapeLength_write (t : Tape) (s : Symbol) : tapeLength (t.write s) = tapeLength t := rfl

theorem tapeLength_moveLeft : ∀ t : Tape, tapeLength t.moveLeft ≤ tapeLength t + 1
  | ⟨[], _, R⟩ => by
      show 0 + (R.length + 1) + 1 ≤ (0 + R.length + 1) + 1
      omega
  | ⟨_ :: L, _, R⟩ => by
      show L.length + (R.length + 1) + 1 ≤ ((L.length + 1) + R.length + 1) + 1
      omega

theorem tapeLength_moveRight : ∀ t : Tape, tapeLength t.moveRight ≤ tapeLength t + 1
  | ⟨L, _, []⟩ => by
      show (L.length + 1) + 0 + 1 ≤ (L.length + 0 + 1) + 1
      omega
  | ⟨L, _, _ :: R⟩ => by
      show (L.length + 1) + R.length + 1 ≤ (L.length + (R.length + 1) + 1) + 1
      omega

theorem tapeLength_applyMove (t : Tape) : ∀ d, tapeLength (applyMove t d) ≤ tapeLength t + 1
  | .stay => Nat.le_succ _
  | .left => tapeLength_moveLeft t
  | .right => tapeLength_moveRight t

theorem tapeLength_step (tm : TM n) (c : Config n) :
    tapeLength (step tm c).tape ≤ tapeLength c.tape + 1 := by
  unfold step
  cases c.state with
  | halted _ => exact Nat.le_succ _
  | running q =>
      show tapeLength (applyMove (c.tape.write _) _) ≤ _
      have h := tapeLength_applyMove (c.tape.write (tm.transition q c.tape.read).write)
        (tm.transition q c.tape.read).move
      rw [tapeLength_write] at h
      exact h

theorem tapeLength_stepO (O : Nat → Bool) (M : OracleTM n) (c : Config n) :
    tapeLength (stepO O M c).tape ≤ tapeLength c.tape + 1 := by
  unfold stepO
  cases c.state with
  | halted _ => exact Nat.le_succ _
  | running q =>
      by_cases hq : M.query q = true
      · simp only [hq, if_true]
        have h := tapeLength_step M.tm
          { state := MachineState.running q, tape := c.tape.write (answerSymbol (O (tapeCode c.tape))) }
        simp only [tapeLength_write] at h
        exact h
      · simp only [hq, Bool.false_eq_true, if_false]
        exact tapeLength_step M.tm c

theorem tapeLength_stepsO (O : Nat → Bool) (M : OracleTM n) (c : Config n) :
    ∀ k, tapeLength (stepsO O M c k).tape ≤ tapeLength c.tape + k
  | 0 => Nat.le_refl _
  | k + 1 => by
      show tapeLength (stepO O M (stepsO O M c k)).tape ≤ tapeLength c.tape + (k + 1)
      have := tapeLength_stepO O M (stepsO O M c k)
      have := tapeLength_stepsO O M c k
      omega

/-- Every queried code within `k` steps is the code of a tape shorter than
the initial tape length plus `k`. -/
theorem queriesO_short (O : Nat → Bool) (M : OracleTM n) (c : Config n) :
    ∀ k, ∀ x ∈ queriesO O M c k, ∃ t : Tape, x = tapeCode t ∧ tapeLength t < tapeLength c.tape + k
  | 0, _, hx => absurd hx (List.not_mem_nil)
  | k + 1, x, hx => by
      rw [show queriesO O M c (k + 1) = queriesO O M c k ++ queryAt M (stepsO O M c k) from rfl,
        List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨t, rfl, ht⟩ := queriesO_short O M c k x hx
        exact ⟨t, rfl, by omega⟩
      · refine ⟨(stepsO O M c k).tape, ?_, ?_⟩
        · unfold queryAt at hx
          cases hs : (stepsO O M c k).state with
          | halted _ => rw [hs] at hx; exact absurd hx (List.not_mem_nil)
          | running q =>
              rw [hs] at hx
              by_cases hq : M.query q = true
              · simp only [hq, if_true, List.mem_singleton] at hx
                exact hx
              · simp only [hq, Bool.false_eq_true, if_false] at hx
                exact absurd hx (List.not_mem_nil)
        · have := tapeLength_stepsO O M c k
          omega

theorem tapeLength_initTape (input : BitString) : tapeLength (initTape input) ≤ input.length + 1 := by
  cases input with
  | nil => exact Nat.le_refl _
  | cons b r => simp [initTape, tapeLength]

/-! ### Oracle programs and their codes -/

abbrev OProgram := (Σ n, OracleTM n) × Polynomial

def flagsCode (M : OracleTM n) : Nat := listCode (List.ofFn (fun i => (M.query i).toNat))

def decodeFlags (n : Nat) (code : Nat) : Fin n → Bool :=
  fun i => (listDecode code).getD i.val 0 == 1

/-- The code of an oracle machine: the machine code paired with its flags. -/
def encodeOracleTM (M : Σ n, OracleTM n) : Nat := pairCode (tmEncode ⟨M.1, M.2.tm⟩) (flagsCode M.2)

def decodeOracleTM (code : Nat) : Option (Σ n, OracleTM n) := do
  let (m, flags) := unpairCode code
  let M ← tmDecode' m
  pure ⟨M.1, ⟨M.2, decodeFlags M.1 flags⟩⟩

def encodeOProgram (P : OProgram) : Nat := pairCode (encodeOracleTM P.1) (listCode P.2)

def decodeOProgram (code : Nat) : Option OProgram := do
  let (m, clock) := unpairCode code
  let M ← decodeOracleTM m
  pure (M, listDecode clock)

theorem decodeFlags_flagsCode (M : OracleTM n) : decodeFlags n (flagsCode M) = M.query := by
  funext i
  simp only [decodeFlags, flagsCode, listDecode_listCode, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some, Fin.eta]
  cases M.query i <;> rfl

theorem decodeOracleTM_encodeOracleTM (M : Σ n, OracleTM n) :
    decodeOracleTM (encodeOracleTM M) = some M := by
  obtain ⟨n, M⟩ := M
  simp [decodeOracleTM, encodeOracleTM, unpairCode_pairCode, tmDecode'_tmEncode, decodeFlags_flagsCode]

theorem decodeOProgram_encodeOProgram (P : OProgram) :
    decodeOProgram (encodeOProgram P) = some P := by
  obtain ⟨M, p⟩ := P
  simp [decodeOProgram, encodeOProgram, unpairCode_pairCode, decodeOracleTM_encodeOracleTM,
    listDecode_listCode]

/-! ### Clocked agreement relative to an oracle -/

def runStateO (O : Nat → Bool) (P : OProgram) (input : BitString) : MachineState P.1.1 :=
  (stepsO O P.1.2 (initConfig P.1.2.tm input) (Polynomial.eval P.2 input.length)).state

def agreesAtO (O : Nat → Bool) (test : BitString → Bool) (P : OProgram) (input : BitString) : Bool :=
  let state := runStateO O P input
  state.isHalted && (state.isAccept == test input)

def agreesCodeO (O : Nat → Bool) (test : BitString → Bool) (code : Nat) (input : BitString) : Bool :=
  match decodeOProgram code with
  | some P => agreesAtO O test P input
  | none => false

/-- Some clocked oracle program decides the test relative to `O`: the
relativized analogue of `HasPolynomialDecider`. -/
def HasOracleDecider (O : Nat → Bool) (test : BitString → Bool) : Prop :=
  ∃ code, ∀ input, agreesCodeO O test code input = true

theorem hasOracleDecider_of_program (O : Nat → Bool) (test : BitString → Bool) (P : OProgram)
    (h : ∀ input, agreesAtO O test P input = true) : HasOracleDecider O test :=
  ⟨encodeOProgram P, fun input => by
    simp only [agreesCodeO, decodeOProgram_encodeOProgram]
    exact h input⟩

end PNP.Complexity.Oracle
