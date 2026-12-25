import PNP.TM.GapCounterPrepare

/-! Read and validate a semantic list after an erased gap. A separate return
routine starts on the previous list's unused suffix, crosses its cursor and
gap, and feeds this 58-state validator in one 61-state machine. -/

namespace PNP.TM.GapValidatedList

open PNP.Strings

def machine : TM 58 := seq GapCounterPrepare.machine ValidatedFields.machine

def check (bound : Nat) (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (count, suffix) => ValidatedFields.check bound count suffix

def resultTape (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => GapCounterPrepare.rejectTape bound gap input leftFrame
  | some (count, suffix) => ValidatedFields.resultTape 0 count bound 0 suffix
      (GapCounterPrepare.copyFrame bound gap count leftFrame) []

theorem run (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 9 * (bound + gap + input.length + 5) * (bound + gap + input.length + 5) ∧
      steps machine ⟨.running machine.start, GapCounterPrepare.inputTape bound gap input leftFrame⟩ k =
        ⟨.halted (if check bound input then .accept else .reject), resultTape bound gap input leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := GapCounterPrepare.run bound gap input leftFrame
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [hp, GapCounterPrepare.resultTape] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject GapCounterPrepare.machine ValidatedFields.machine _ _ i ht
      refine ⟨k, Nat.le_trans (Nat.le_trans hk hi) ?_, by simpa only [check, resultTape, hp] using hu⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 7 ≤ 9))
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      simp only [hp, GapCounterPrepare.resultTape] at ht
      obtain ⟨j, hj, hu⟩ := ValidatedFields.traverse_quadratic count bound 0 payload
        (GapCounterPrepare.copyFrame bound gap count leftFrame) []
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs GapCounterPrepare.machine ValidatedFields.machine _ _ _ i j
        (if ValidatedFields.check bound count payload then .accept else .reject) ht hu
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count payload hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hm := Nat.mul_le_mul (show 2 * (count + bound + 0 + payload.length + 4) ≤ 2 * (bound + gap + input.length + 5) by omega)
        (show count + bound + 0 + payload.length + 4 ≤ bound + gap + input.length + 5 by omega)
      have hsum := Nat.add_le_add hi (Nat.le_trans hj hm)
      refine ⟨k, Nat.le_trans hk ?_, by simpa only [check, resultTape, hp] using hv⟩
      simp only [Nat.mul_assoc] at hsum ⊢
      omega

theorem result_keepsFrames (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape bound gap input leftFrame) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      simpa only [resultTape, GapCounterPrepare.resultTape, hp] using GapCounterPrepare.result_keepsFrames bound gap input leftFrame
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      simpa only [resultTape, hp] using GapCounterPrepare.keepsFrames_outer bound gap count leftFrame _
        (ValidatedFields.resultTape_keepsFrames 0 count bound 0 payload (GapCounterPrepare.copyFrame bound gap count leftFrame) [])

theorem accepts_iff (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, GapCounterPrepare.inputTape bound gap input leftFrame⟩ k).state = .halted .accept) ↔
      check bound input = true := by
  obtain ⟨k, _, ht⟩ := run bound gap input leftFrame
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check bound input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩



open SegmentScan

/-- Head is on the next raw header, behind the previous traversal's cursor. -/
def resumeTape (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: leftFrame))
    (input.map bitToSymbol ++ [.blank])

def returnMachine : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one | 2, .blank => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem return_exact (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    steps returnMachine ⟨.running returnMachine.start, resumeTape bound gap input leftFrame⟩
      (bound + gap + 3) =
      ⟨.halted .accept, GapCounterPrepare.inputTape bound gap input leftFrame⟩ := by
  let tail := input.map bitToSymbol ++ [Symbol.blank]
  let lead := List.replicate gap Symbol.blank ++ List.replicate bound Symbol.one
  have hf : steps returnMachine ⟨.running returnMachine.start, resumeTape bound gap input leftFrame⟩ 1 =
      ⟨.running 1, fromRight (lead ++ .mark :: leftFrame) (.mark :: tail)⟩ := by
    cases input <;> rfl
  have hc := step_left returnMachine 1 .mark .mark (.running 2) (lead ++ .mark :: leftFrame) tail rfl
  have hs := scan_left returnMachine 2 id lead (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs; rcases List.mem_append.mp hs with hs | hs <;>
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  have he := step_right returnMachine 2 .mark .mark (.halted .accept) leftFrame (lead.reverse ++ .mark :: tail) rfl
  have ht : steps returnMachine ⟨.running returnMachine.start, resumeTape bound gap input leftFrame⟩
      (1 + 1 + lead.length + 1) =
      ⟨.halted .accept, GapCounterPrepare.inputTape bound gap input leftFrame⟩ := by
    rw [steps_add, steps_add, steps_add, hf]
    simp only [steps_succ, steps_zero]
    rw [hc, hs]
    simpa [GapCounterPrepare.inputTape, BoundedUnary.layout, lead, tail, List.reverse_append, List.append_assoc] using he
  have heq : 1 + 1 + lead.length + 1 = bound + gap + 3 := by simp [lead]; omega
  rwa [heq] at ht

def nextMachine : TM 61 := seq returnMachine machine

theorem next_run (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 10 * (bound + gap + input.length + 5) * (bound + gap + input.length + 5) ∧
      steps nextMachine ⟨.running nextMachine.start, resumeTape bound gap input leftFrame⟩ k =
        ⟨.halted (if check bound input then .accept else .reject), resultTape bound gap input leftFrame⟩ := by
  obtain ⟨j, hj, ht⟩ := run bound gap input leftFrame
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs returnMachine machine _ _ _ (bound + gap + 3) j
    (if check bound input then .accept else .reject) (return_exact bound gap input leftFrame) ht
  refine ⟨k, ?_, hu⟩
  let size := bound + gap + input.length + 5
  have hsmall : bound + gap + 3 ≤ size := by omega
  have hsq := Nat.mul_le_mul_left size (show 1 ≤ size by omega)
  simp only [Nat.mul_one] at hsq
  change j ≤ 9 * size * size at hj
  change k ≤ 10 * size * size
  simp only [Nat.mul_assoc] at hj ⊢
  omega

end PNP.TM.GapValidatedList
