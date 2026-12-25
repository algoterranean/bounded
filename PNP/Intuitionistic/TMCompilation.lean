import PNP.Intuitionistic.BlockInput
import PNP.Intuitionistic.ProgramComposition
import PNP.Intuitionistic.SATCompute

/-! Compilation of the existing four-symbol TM model, including raw input
preparation, to the frozen arithmetic encoding. The construction is uniform
in the finite machine and has quadratic setup plus four steps per source
transition. No SAT-deciding source machine is assumed to exist. -/
namespace PNP.Intuitionistic.SATArithmetic.TMCompilation

open PNP.TM

def program {n : Nat} (M : TM n) : Program (16 + BlockMachine.size n) :=
  ProgramSeq.program BlockInput.program (BlockMachine.program M)

def word (x : Nat) : List Bool := BlockInput.inputWord x (bitLength x - 1)

def result : HaltState → Nat
  | .reject => 0
  | .accept => 1

theorem loaded_code {n : Nat} (M : TM n) (w : List Bool) :
    (Config3.mk (running3 (BlockMachine.program M).start)
      (Tape3.fromRight [0] (BlockInput.blocks w ++ [0]))).code =
      (BlockMachine.config (initConfig M w)).code := by
  change configCode (M.start.val + 2) 0
    (Tape3.fromRight [0] (BlockInput.blocks w ++ [0])).rightCode = _
  rw [Tape3.fromRight_rightCode, stackCode_append_zero, BlockInput.blocks_symbols]
  cases w with
  | nil =>
      simp [BlockMachine.config, BlockMachine.sourceState, BlockMachine.liftState,
        BlockMachine.tape, BlockMachine.leftBlocks, BlockMachine.rightBlocks,
        BlockMachine.low, BlockMachine.high, BlockMachine.symbolCode, initConfig, initTape,
        running3, Config3.code, Tape3.leftCode, Tape3.rightCode, stackCode]
  | cons b w => rfl

/-- The compiled machine begins on the same raw positive binary word code.
The initial input is not supplied in pre-expanded block form. -/
theorem execution {n : Nat} (M : TM n) (x time : Nat) (h : HaltState)
    (hx : 1 ≤ x) (hr : (PNP.TM.steps M (initConfig M (word x)) time).state = .halted h) :
    ∃ k, k ≤ BlockInput.loadTime (bitLength x - 1) + 4 * time ∧
      Execution (program M).code x (result h) k := by
  let w := word x
  let middle := Tape3.fromRight [0] (BlockInput.blocks w ++ [0])
  let c₀ : Config3 16 := ⟨running3 0, Tape3.fromRight [] (w.map BlockInput.raw ++ [0])⟩
  let q := BlockMachine.program M
  let out := q.runFrom ⟨running3 q.start, middle⟩ (4 * time)
  have hw : w.length = bitLength x - 1 := BlockInput.inputWord_length _ _
  have hp : BlockInput.program.runFrom c₀ (BlockInput.loadTime (bitLength x - 1)) = ⟨1, middle⟩ := by
    have he := BlockInput.load_exact w
    rw [hw] at he
    exact he
  have hs := (q.runFrom_code_congr (loaded_code M w) (4 * time)).trans
    (BlockMachine.run_compiles M (initConfig M w) time)
  have hstate : out.state.val = result h := by
    have he := (configCode_inj.mp hs).1
    change out.state.val = (BlockMachine.liftState
      (BlockMachine.sourceState (PNP.TM.steps M (initConfig M w) time).state)).val at he
    rw [hr] at he
    cases h <;> exact he
  obtain ⟨k, hk, he⟩ := ProgramSeq.bounded_run BlockInput.program q c₀ middle out
    (BlockInput.loadTime (bitLength x - 1)) (4 * time) hp rfl
  have hinit : ((program M).initial x).code =
      (c₀.mapState (ProgramSeq.left q)).code := by
    simp only [Program.initial, Config3.code, Tape3.ofList_rightCode]
    change configCode 2 0 (stackCode (inputSymbols x (bitLength x - 1))) =
      configCode 2 0 (Tape3.fromRight [] (w.map BlockInput.raw ++ [0])).rightCode
    rw [Tape3.fromRight_rightCode, stackCode_append_zero]
    simp only [w, word, BlockInput.inputWord_symbols]
  have hc := (program M).runFrom_code_congr hinit k
  change ((program M).run x k).code = ((program M).runFrom (c₀.mapState (ProgramSeq.left q)) k).code at hc
  change (program M).runFrom (c₀.mapState (ProgramSeq.left q)) k = out.mapState (ProgramSeq.right 16) at he
  rw [he] at hc
  have heq := (configCode_inj.mp hc).1
  have hb : result h ≤ 1 := by cases h <;> decide
  change ((program M).run x k).state.val = (ProgramSeq.right 16 out.state).val at heq
  simp only [ProgramSeq.right, hstate, show result h < 2 by omega] at heq
  exact ⟨k, hk, ((program M).execution_iff x (result h) k hx).mpr ⟨hb, heq⟩⟩

private theorem linear_pow (n : Nat) : n + 4 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
      have he : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [he, Nat.pow_succ]
      omega

theorem loadTime_bound (n : Nat) : BlockInput.loadTime n ≤ 2 ^ (2 * n + 4) := by
  have hpoly : BlockInput.loadTime n ≤ (n + 4) ^ 2 := by
    simp only [BlockInput.loadTime, Nat.pow_two, Nat.mul_add, Nat.add_mul]
    omega
  have hp := Nat.pow_le_pow_left (linear_pow n) 2
  rw [← Nat.pow_mul] at hp
  have he : (n + 2) * 2 = 2 * n + 4 := by omega
  rw [he] at hp
  exact Nat.le_trans hpoly hp

theorem overhead_bound (a x time : Nat) (ht : time ≤ 2 ^ (a * (bitLength x + 1))) :
    BlockInput.loadTime (bitLength x - 1) + 4 * time ≤
      2 ^ ((a + 5) * (bitLength x + 1)) := by
  let L := bitLength x + 1
  let e := (a + 4) * L
  have hL : 1 ≤ L := by omega
  have hload : BlockInput.loadTime (bitLength x - 1) ≤ 2 ^ e :=
    Nat.le_trans (loadTime_bound _) (Nat.pow_le_pow_right (by decide) (by
      dsimp [e, L]; simp only [Nat.add_mul]; omega))
  have htime : 4 * time ≤ 2 ^ e := by
    have hm := Nat.mul_le_mul_left 4 ht
    have he : 4 * 2 ^ (a * L) = 2 ^ (a * L + 2) := by simp [Nat.pow_add, Nat.mul_comm]
    rw [he] at hm
    exact Nat.le_trans hm (Nat.pow_le_pow_right (by decide) (by dsimp [e]; rw [Nat.add_mul]; omega))
  have he : e + 1 ≤ (a + 5) * L := by dsimp [e]; simp only [Nat.add_mul]; omega
  exact Nat.le_trans (show _ ≤ 2 ^ (e + 1) by rw [Nat.pow_succ]; omega)
    (Nat.pow_le_pow_right (by decide) he)

/-- A concrete source-machine implementation of decideSAT with a proved
time bound suffices; this theorem supplies the entire encoding/simulation
and clock conversion. The source-machine premise is still outstanding. -/
theorem exponentialSolver_of_TM {n : Nat} (M : TM n) (a : Nat)
    (hM : ∀ x, 1 ≤ x → ∃ time, time ≤ 2 ^ (a * (bitLength x + 1)) ∧
      (PNP.TM.steps M (initConfig M (word x)) time).state =
        .halted (if decideSAT x then .accept else .reject)) :
    ExponentialSolver (program M).code (a + 5) := by
  intro x hx
  obtain ⟨time, ht, hr⟩ := hM x hx
  obtain ⟨k, hk, he⟩ := execution M x time (if decideSAT x then .accept else .reject) hx hr
  refine ⟨k, Nat.le_trans hk (overhead_bound a x time ht), ?_⟩
  cases hd : decideSAT x with
  | false =>
      have hn : ¬ SATLanguage x := by rw [← decideSAT_correct, hd]; decide
      exact Or.inr ⟨by simpa [hd, result] using he, hn⟩
  | true => exact Or.inl ⟨by simpa [hd, result] using he, (decideSAT_correct x).mp hd⟩

end PNP.Intuitionistic.SATArithmetic.TMCompilation
