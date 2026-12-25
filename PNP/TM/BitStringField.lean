import PNP.TM.CountedBits
import PNP.TM.CountedList
import PNP.TM.UnaryGrow

/-! Parse a counted binary string, retaining its payload in the length
header's former cells. One cursor cell is allocated by shifting the suffix. -/

namespace PNP.TM.BitStringField

open PNP.Strings PNP.Complexity SegmentScan

def inputTape (input : BitString) (older : List Symbol) : Tape :=
  fromRight (.mark :: older) (input.map bitToSymbol ++ [.blank])

def enter : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept, .mark, .right⟩
    | s => ⟨.halted .reject, s, .stay⟩

def prelude : TM 7 := seq UnaryGrow.insertMachine enter
def readMachine : TM 10 := seq CountedList.headerMachine CountedBits.machine
def machine : TM 17 := seq prelude readMachine
def timePolynomial : Polynomial := [38, 20, 2]

theorem timePolynomial_eval (length : Nat) :
    Polynomial.eval timePolynomial length = 2 * (length + 4) * (length + 4) + 4 * length + 6 := by
  simp only [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_zero, Nat.add_zero,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

theorem prelude_run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 2 * input.length + 4 ∧
      steps prelude ⟨.running prelude.start, inputTape input older⟩ k =
        ⟨.halted .accept, inputTape input (.mark :: older)⟩ := by
  have he : steps enter ⟨.running enter.start, UnaryGrow.cursorTape 0 input (.mark :: older)⟩ 1 =
      ⟨.halted .accept, inputTape input (.mark :: older)⟩ := by cases input <;> rfl
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs UnaryGrow.insertMachine enter _ _ _ (2 * input.length + 3) 1 .accept
    (UnaryGrow.insert_run input (.mark :: older)) he
  exact ⟨k, by omega, ht⟩

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => fromRight ((input.map bitToSymbol).reverse ++ .mark :: .mark :: older) [.blank]
  | some (count, payload) => CountedBits.resultTape [] count 0 payload older []

theorem read_run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 2 * input.length + 2 + 2 * (input.length + 4) * (input.length + 4) ∧
      steps readMachine ⟨.running readMachine.start, inputTape input (.mark :: older)⟩ k =
        ⟨.halted (if (PrefixCode.bits.parse input).isSome then .accept else .reject), resultTape input older⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      obtain ⟨k, hk, ht⟩ := seq_bounded_reject CountedList.headerMachine CountedBits.machine _ _ (input.length + 1)
        (CountedList.prepare_reject input (.mark :: older) [] hp)
      exact ⟨k, by omega, by simpa only [PrefixCode.bits, hp, resultTape] using ht⟩
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      have hh := CountedList.prepare_run input payload count (.mark :: older) [] hp
      obtain ⟨j, hj, ht⟩ := CountedBits.run_quadratic [] count 0 payload older []
      obtain ⟨k, hk, hu⟩ := seq_bounded_runs CountedList.headerMachine CountedBits.machine _ _ _ (2 * count + 2) j
        (if count ≤ payload.length then .accept else .reject) hh ht
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count payload hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hquad := Nat.mul_le_mul (show 2 * (count + 0 + 4) ≤ 2 * (input.length + 4) by omega)
        (show count + 0 + 4 ≤ input.length + 4 by omega)
      refine ⟨k, by omega, ?_⟩
      by_cases h : count ≤ payload.length <;> simpa [PrefixCode.bits, hp, h, resultTape] using hu

theorem run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine ⟨.running machine.start, inputTape input older⟩ k =
        ⟨.halted (if (PrefixCode.bits.parse input).isSome then .accept else .reject), resultTape input older⟩ := by
  obtain ⟨i, hi, ht⟩ := prelude_run input older
  obtain ⟨j, hj, hu⟩ := read_run input older
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs prelude readMachine _ _ _ i j
    (if (PrefixCode.bits.parse input).isSome then .accept else .reject) ht hu
  exact ⟨k, by rw [timePolynomial_eval]; omega, hv⟩

def nextFrame (bits : BitString) (older : List Symbol) : List Symbol :=
  List.replicate bits.length .blank ++ .mark :: ((bits.map bitToSymbol).reverse ++ .mark :: older)

theorem result_success (input bits suffix : BitString) (older : List Symbol)
    (hp : PrefixCode.bits.parse input = some (bits, suffix)) :
    resultTape input older = inputTape suffix (nextFrame bits older) := by
  obtain ⟨⟨count, payload⟩, hc, ht⟩ := Option.bind_eq_some_iff.mp hp
  dsimp only at ht
  split at ht
  next hlen =>
    cases Option.some.inj ht
    simp only [resultTape, hc]
    rw [CountedBits.result_success [] count 0 payload older [] hlen]
    simp [inputTape, nextFrame, CountedBits.finishedTape, List.length_take, Nat.min_eq_left hlen]
  next => contradiction

theorem parsed_run (input bits suffix : BitString) (older : List Symbol)
    (hp : PrefixCode.bits.parse input = some (bits, suffix)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine ⟨.running machine.start, inputTape input older⟩ k =
        ⟨.halted .accept, inputTape suffix (nextFrame bits older)⟩ := by
  obtain ⟨k, hk, ht⟩ := run input older
  exact ⟨k, hk, by simpa only [hp, Option.isSome_some, ↓reduceIte, result_success input bits suffix older hp] using ht⟩

theorem result_keepsFrames (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape input older) := by
  cases hp : PrefixCode.parseNat input with
  | none => exact ⟨(input.map bitToSymbol).reverse ++ [.mark], [], by simp [resultTape, hp, fromRight], by simp [resultTape, hp, fromRight]⟩
  | some parsed => obtain ⟨count, payload⟩ := parsed; simpa only [resultTape, hp] using CountedBits.result_keepsFrames [] count 0 payload older []

theorem result_span (input : BitString) (older : List Symbol) :
    tapeSpan (resultTape input older) = input.length + older.length + 3 := by
  cases hp : PrefixCode.parseNat input with
  | none => simp [resultTape, hp, fromRight, tapeSpan]; omega
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count payload hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      simp only [resultTape, hp, CountedBits.result_span, List.length_nil]
      omega

theorem accepts_iff (input : BitString) (older : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, inputTape input older⟩ k).state = .halted .accept) ↔
      (PrefixCode.bits.parse input).isSome = true := by
  obtain ⟨k, _, ht⟩ := run input older
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (PrefixCode.bits.parse input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.TM.BitStringField
