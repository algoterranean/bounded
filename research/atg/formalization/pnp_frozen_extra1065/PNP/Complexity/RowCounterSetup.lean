import PNP.Complexity.TransitionRowCounter
import PNP.TM.InputStateBound

/-! Construct the protected row counter and exact transition bound from the
actual state-count header. Five extra bound cells become permanent delimiter
and guard cells. The retained state count itself becomes the remote counter. -/

namespace PNP.Complexity.RowCounterSetup

open PNP.Strings PNP.TM SegmentScan

def growTwentyNine : TM 175 := Repeat.machine UnaryGrow.machine 29
def seedTail : TM 184 := seq UnaryGrow.insertMachine (seq growTwentyNine StateBound.returnMachine)
def seedMachine : TM 185 := seq StateBound.headerMachine seedTail
def enlargedMachine : TM 264 := seq seedMachine UnaryBoundLoop.machine

theorem seed_run (count : Nat) (suffix : BitString) (older : List Symbol) :
    ∃ k, k ≤ 2 * count + 60 * suffix.length + 153 ∧
      steps seedMachine ⟨.running seedMachine.start, StateBound.inputTape (PrefixCode.encodeNat count ++ suffix) older⟩ k =
        ⟨.halted .accept, UnaryBoundLoop.layout 0 count 29 suffix older⟩ := by
  obtain ⟨i, hi, ht⟩ := UnaryGrow.repeat_run 29 0 suffix (.mark :: StateBound.sourceFrame count older)
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs growTwentyNine StateBound.returnMachine _ _ _ i (29 + count + 3) .accept
    ht (StateBound.return_exact count 29 suffix older)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs UnaryGrow.insertMachine (seq growTwentyNine StateBound.returnMachine) _ _ _
    (2 * suffix.length + 3) j .accept (UnaryGrow.insert_run suffix (.mark :: StateBound.sourceFrame count older)) hu
  obtain ⟨t, htb, hw⟩ := seq_bounded_runs StateBound.headerMachine seedTail _ _ _ (count + 1) k .accept
    (StateBound.header_exact count suffix older) hv
  exact ⟨t, by omega, hw⟩

theorem enlarged_parsed_run (input suffix : BitString) (count : Nat) (older : List Symbol)
    (hp : PrefixCode.parseNat input = some (count, suffix)) :
    ∃ k, k ≤ 26 * (input.length + 5) * (input.length + 5) ∧
      steps enlargedMachine ⟨.running enlargedMachine.start, StateBound.inputTape input older⟩ k =
        ⟨.halted .accept, UnaryBoundLoop.outputTape count (12 * (count + 2) + 5) suffix older⟩ := by
  obtain ⟨i, hi, ht⟩ := seed_run count suffix older
  rw [PrefixCode.parseNat_reconstruct input count suffix hp] at ht
  obtain ⟨j, hj, hu⟩ := UnaryBoundLoop.loop_run 0 count 29 suffix older (26 * (count + suffix.length + 5)) (by omega)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs seedMachine UnaryBoundLoop.machine _ _ _ i j .accept ht hu
  have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count suffix hp)
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  have hm := Nat.mul_le_mul (show count ≤ input.length by omega)
    (show 26 * (count + suffix.length + 5) ≤ 26 * (input.length + 5) by omega)
  have hl : 2 * count + 60 * suffix.length ≤ 60 * input.length := by omega
  have hj' : j ≤ input.length * (26 * (input.length + 5)) + 1 := by omega
  have hb : 29 + 12 * count = 12 * (count + 2) + 5 := by omega
  refine ⟨k, ?_, by simpa only [enlargedMachine, Nat.zero_add, hb] using hv⟩
  simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hj' ⊢
  rw [Nat.mul_comm input.length 26] at hj'
  omega

theorem enlarged_reject (input : BitString) (older : List Symbol) (hp : PrefixCode.parseNat input = none) :
    ∃ k, k ≤ input.length + 1 ∧
      steps enlargedMachine ⟨.running enlargedMachine.start, StateBound.inputTape input older⟩ k =
        ⟨.halted .reject, StateBound.rejectTape input older⟩ := by
  obtain ⟨i, hi, ht⟩ := seq_bounded_reject StateBound.headerMachine seedTail _ _ (input.length + 1)
    (StateBound.header_reject input older hp)
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject seedMachine UnaryBoundLoop.machine _ _ i ht
  exact ⟨k, Nat.le_trans hk hi, hu⟩

def install : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.running 2, .zero, .right⟩
    | 2, .one => ⟨.running 3, .mark, .right⟩
    | 3, .one => ⟨.running 4, .mark, .right⟩
    | 4, .one => ⟨.running 5, .mark, .right⟩
    | 5, .one => ⟨.running 6, .one, .right⟩
    | 6, .one => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem install_exact (count bound : Nat) (suffix : BitString) (older : List Symbol) :
    steps install ⟨.running install.start, UnaryBoundLoop.outputTape count (bound + 5) suffix older⟩ 7 =
      ⟨.halted .accept, GapCounterPrepare.inputTape bound 0 suffix
        (TransitionRowNavigation.protectedFrame [] (OuterCounter.frame 0 count older))⟩ := by
  have hrep : List.replicate (bound + 5) Symbol.one = List.replicate 5 Symbol.one ++ List.replicate bound Symbol.one := by
    rw [List.replicate_append_replicate, Nat.add_comm]
  simp only [UnaryBoundLoop.outputTape, BoundedUnary.layout, List.replicate_zero, List.nil_append, hrep]
  cases bound <;> rfl

def finishMachine : TM 8 := seq install TransitionRowNavigation.toSuffix
def machine : TM 272 := seq enlargedMachine finishMachine

theorem finish_run (count bound : Nat) (suffix : BitString) (older : List Symbol) :
    ∃ k, k ≤ bound + 8 ∧
      steps finishMachine ⟨.running finishMachine.start, UnaryBoundLoop.outputTape count (bound + 5) suffix older⟩ k =
        ⟨.halted .accept, TransitionRowCounter.layout bound 0 0 count suffix [] older⟩ := by
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs install TransitionRowNavigation.toSuffix _ _ _ 7 (bound + 0 + 1) .accept
    (install_exact count bound suffix older) (TransitionRowNavigation.toSuffix_exact bound 0 suffix
      (TransitionRowNavigation.protectedFrame [] (OuterCounter.frame 0 count older)))
  exact ⟨k, by omega, ht⟩

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => StateBound.rejectTape input older
  | some (count, suffix) => TransitionRowCounter.layout (12 * (count + 2)) 0 0 count suffix [] older

theorem run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 29 * (input.length + 5) * (input.length + 5) ∧
      steps machine ⟨.running machine.start, StateBound.inputTape input older⟩ k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject), resultTape input older⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      obtain ⟨i, hi, ht⟩ := enlarged_reject input older hp
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject enlargedMachine finishMachine _ _ i ht
      have hm := Nat.mul_le_mul_left (29 * (input.length + 5)) (show 1 ≤ input.length + 5 by omega)
      simp only [Nat.mul_one] at hm
      exact ⟨k, by omega, by simpa only [resultTape, hp] using hu⟩
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      obtain ⟨i, hi, ht⟩ := enlarged_parsed_run input suffix count older hp
      obtain ⟨j, hj, hu⟩ := finish_run count (12 * (count + 2)) suffix older
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs enlargedMachine finishMachine _ _ _ i j .accept ht hu
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count suffix hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hsmall : 12 * (count + 2) + 8 ≤ 12 * (input.length + 5) := by omega
      have hsq := Nat.mul_le_mul_right (input.length + 5) (show 12 ≤ 3 * (input.length + 5) by omega)
      refine ⟨k, ?_, by simpa only [resultTape, hp] using hv⟩
      simp only [Nat.mul_assoc] at hi hsq ⊢
      omega

theorem result_keepsFrames (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape input older) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [resultTape, hp]
      exact ⟨List.replicate input.length .one, [], rfl, rfl⟩
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      simp only [resultTape, hp]
      exact TransitionRowCounter.layout_keepsFrames _ _ _ _ _ _ _

def rawMachine : TM 312 := seq InputBackup.machine machine
def timePolynomial : Polynomial := [739, 306, 33]

theorem raw_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps rawMachine (initConfig rawMachine input) k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject),
          resultTape input (InputStateBound.sourceFrame input)⟩ := by
  obtain ⟨i, hi, hb⟩ := InputBackup.backup_run input
  rw [InputStateBound.backup_bound_layout] at hb
  obtain ⟨j, hj, ht⟩ := run input (InputStateBound.sourceFrame input)
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs InputBackup.machine machine (initTape input) _ _ i j
    (if (PrefixCode.parseNat input).isSome then .accept else .reject) hb ht
  refine ⟨k, Nat.le_trans hk ?_, hu⟩
  have hsum := Nat.add_le_add hi hj
  have hpoly : Polynomial.eval InputBackup.timePolynomial input.length +
      29 * (input.length + 5) * (input.length + 5) = Polynomial.eval timePolynomial input.length := by
    simp only [InputBackup.timePolynomial, timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul,
      Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]
    have hsq : 29 * input.length * input.length = input.length * input.length * 29 := by
      simp only [Nat.mul_comm, Nat.mul_assoc]
    rw [hsq]
    omega
  rwa [hpoly] at hsum

theorem raw_preserves_source (input : BitString) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps rawMachine (initConfig rawMachine input) k).IsHalted ∧
      (steps rawMachine (initConfig rawMachine input) k).tape.left =
        before ++ .mark :: ((input.map bitToSymbol).reverse ++ [.mark]) := by
  obtain ⟨k, hk, ht⟩ := raw_run input
  obtain ⟨before, _, hf, _⟩ := result_keepsFrames input (InputStateBound.sourceFrame input)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]; exact ⟨_, rfl⟩
  · simpa only [ht, InputStateBound.sourceFrame] using hf

theorem parsed_raw_run (input suffix : BitString) (count : Nat)
    (hp : PrefixCode.parseNat input = some (count, suffix)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps rawMachine (initConfig rawMachine input) k =
        ⟨.halted .accept, TransitionRowCounter.layout (12 * (count + 2)) 0 0 count suffix [] (InputStateBound.sourceFrame input)⟩ := by
  simpa only [resultTape, hp] using raw_run input

end PNP.Complexity.RowCounterSetup
