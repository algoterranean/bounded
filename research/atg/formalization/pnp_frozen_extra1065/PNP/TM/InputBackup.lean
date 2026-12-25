import PNP.TM.ReserveCopySpace

/-!
# A polynomial-time backup from the standard raw-input configuration

A four-state prelude brackets the entire binary input using the blank cells
immediately outside it. The 36-state allocator/copier then creates the scratch
and leaves a working copy under the head, with the original word behind its
left anchor. The resulting 40-state TM starts on `initTape`; neither marked
source boundaries nor preallocated scratch appear in its precondition.

This gives the verifier a concrete source-preserving initialization operation.
Parsing the working copy, clearing/reusing its region, and implementing replay
remain separate obligations. The output word alone is the identity function;
the stronger exact-tape theorem is the reason for this backup routine.
-/

namespace PNP.TM.InputBackup

open PNP.Strings PNP.Complexity SegmentScan

def bracketMachine : TM 4 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .blank => ⟨.running 2, .mark, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .blank => ⟨.running 3, .mark, .left⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem bracket_exact (input : BitString) :
    steps bracketMachine (initConfig bracketMachine input) (2 * input.length + 4) =
      ⟨.halted .accept, ReserveCopySpace.inputTape input [] []⟩ := by
  have hleft : steps bracketMachine (initConfig bracketMachine input) 2 =
      ⟨.running 2, fromRight [.mark] (input.map bitToSymbol)⟩ := by
    cases input <;> rfl
  have hscan := scan_right bracketMachine 2 id (input.map bitToSymbol) [.mark] [] (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    cases b <;> rfl)
  simp only [List.append_nil, List.map_id, List.length_map] at hscan
  have hend : steps bracketMachine
      ⟨.running 2, fromRight ((input.map bitToSymbol).reverse ++ [.mark]) []⟩ 1 =
      ⟨.running 3, fromLeft ((input.map bitToSymbol).reverse ++ [.mark]) [.mark]⟩ := by
    exact step_left bracketMachine 2 .blank .mark (.running 3)
      ((input.map bitToSymbol).reverse ++ [.mark]) [] rfl
  have hback := scan_left bracketMachine 3 id (input.map bitToSymbol).reverse [.mark] [.mark] (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at hback
  have hhome := step_right bracketMachine 3 .mark .mark (.halted .accept) []
    (input.map bitToSymbol ++ [.mark]) rfl
  have htime : 2 * input.length + 4 = 2 + input.length + 1 + input.length + 1 := by omega
  rw [htime, steps_add, steps_add, steps_add, steps_add, hleft, hscan, hend, hback]
  exact hhome

def machine : TM 40 := seq bracketMachine ReserveCopySpace.copyMachine

def timePolynomial : Polynomial := [14, 16, 4]

/-- The actual final tape contains both copies. There are no setup hypotheses. -/
theorem backup_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted .accept, BinaryCopy.copiedTape input 1 [.mark] []⟩ := by
  obtain ⟨j, hj, ht⟩ := ReserveCopySpace.reserve_copy_run input [] []
  obtain ⟨k, hk, hrun⟩ := seq_bounded_runs bracketMachine ReserveCopySpace.copyMachine (initTape input)
    (ReserveCopySpace.inputTape input [] []) (BinaryCopy.copiedTape input 1 [.mark] [])
    (2 * input.length + 4) j .accept (bracket_exact input) ht
  refine ⟨k, Nat.le_trans hk ?_, hrun⟩
  have hsum := Nat.add_le_add_left hj (2 * input.length + 4)
  have hpoly : 2 * input.length + 4 +
      (ReserveCopySpace.reserveTime input.length 0 + input.length * (2 * input.length + 3) + 1) =
      Polynomial.eval timePolynomial input.length := by
    simp [ReserveCopySpace.reserveTime, timePolynomial, Polynomial.eval,
      Nat.mul_add, Nat.mul_comm input.length 4, Nat.mul_left_comm input.length 2,
      Nat.mul_left_comm input.length 4]
    omega
  simpa only [List.length_nil, hpoly] using hsum

theorem backup_computes :
    ComputesWithin machine id (Polynomial.eval timePolynomial) := by
  intro input
  obtain ⟨k, hk, ht⟩ := backup_run input
  refine ⟨k, hk, ?_, ?_⟩
  · rw [ht]
    exact ⟨.accept, rfl⟩
  · rw [ht]
    exact BinaryCopy.copiedTape_output input 0 [.mark] []

end PNP.TM.InputBackup
