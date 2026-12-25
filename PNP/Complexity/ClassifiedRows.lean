import PNP.Complexity.MasterState

/-! A single fixed controller classifies the actual exterior state before
selecting a row. Running states reach their row; encoded halts remain at the
master's first bit in distinct running dispatch states. -/

namespace PNP.Complexity.ClassifiedRows

open PNP.Strings PNP.TM Encoding SegmentScan Tape UniversalBoundedNP

def classEmbed (q : Fin 35) : Fin 89 := ⟨q.val, by omega⟩
def rowEmbed (q : Fin 53) : Fin 89 := ⟨35 + q.val, by omega⟩
def selected : Fin 89 := 88

def rowResume : HaltState → MachineState 89
  | .accept => .running selected
  | .reject => .halted .reject

def machine : TM 89 where
  start := classEmbed StoredStateClassify.machine.start
  transition := fun q s =>
    if h : q.val < 35 then
      if q.val = 32 then ⟨.running (rowEmbed MasterRows.machine.start), s, .stay⟩
      else
        let tr := StoredStateClassify.machine.transition ⟨q.val, h⟩ s
        ⟨Subroutine.mapState classEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 88 then
      let tr := MasterRows.machine.transition ⟨q.val - 35, by omega⟩ s
      ⟨Subroutine.mapState rowEmbed rowResume tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

theorem class_transition (q : Fin 35) (s : Symbol) (next : Fin 35)
    (hn : (StoredStateClassify.machine.transition q s).nextState = .running next) :
    machine.transition (classEmbed q) s =
      ⟨.running (classEmbed next), (StoredStateClassify.machine.transition q s).write,
        (StoredStateClassify.machine.transition q s).move⟩ := by
  by_cases hq : q.val = 32
  · have he : q = StoredStateClassify.done .running := Fin.ext hq
    subst q
    have ht := congrArg Config.state (StoredStateClassify.done_step .running ⟨[], s, []⟩)
    change (StoredStateClassify.machine.transition (StoredStateClassify.done .running) s).nextState = .halted .reject at ht
    rw [hn] at ht
    cases ht
  · simp [machine, classEmbed, q.isLt, hq, hn, Subroutine.mapState]

theorem row_transition (q : Fin 53) (s : Symbol) :
    machine.transition (rowEmbed q) s =
      ⟨Subroutine.mapState rowEmbed rowResume (MasterRows.machine.transition q s).nextState,
        (MasterRows.machine.transition q s).write, (MasterRows.machine.transition q s).move⟩ := by
  simp [machine, rowEmbed, show ¬ 35 + q.val < 35 by omega, show 35 + q.val < 88 by omega]

theorem enter_rows (tape : Tape) :
    step machine ⟨.running (classEmbed (StoredStateClassify.done .running)), tape⟩ =
      ⟨.running (rowEmbed MasterRows.machine.start), tape⟩ := by
  cases tape <;> rfl

def outputState : MachineState n → MachineState 89
  | .running _ => .running selected
  | .halted result => .running (classEmbed (StoredStateClassify.done (MasterState.classification (.halted (n := n) result))))

def outputTape (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock : Nat) (later : List Symbol) : Tape :=
  match state with
  | .running q => MasterRows.cursor M q bits clock later
  | .halted result => MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock))
      (encodeMachineState (.halted (n := n) result)) later

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem classify_run (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock : Nat) (later : List Symbol) :
    ∃ k, k ≤ 16 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      steps machine ⟨.running machine.start,
        MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later⟩ k =
        ⟨.running (classEmbed (StoredStateClassify.done (MasterState.classification state))),
          MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later⟩ := by
  obtain ⟨k, hk, ht⟩ := MasterState.run M state bits clock later
  have hs := Subroutine.steps_running StoredStateClassify.machine machine classEmbed class_transition _ k
    (StoredStateClassify.done (MasterState.classification state)) (congrArg Config.state ht)
  rw [ht] at hs
  exact ⟨k, hk, hs⟩

/-- All semantic states are handled by this one machine. The running result
is a selected row, while either halt code returns at the untouched master
start without entering the row selector. -/
theorem run (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock : Nat) (later : List Symbol) :
    ∃ k, k ≤ 40 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      steps machine ⟨.running machine.start,
        MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later⟩ k =
        ⟨outputState state, outputTape M state bits clock later⟩ := by
  obtain ⟨a, ha, h0⟩ := classify_run M state bits clock later
  cases state with
  | running q =>
    obtain ⟨b, hb, h1⟩ := MasterRows.run M q bits clock later
    obtain ⟨c, hc, h2⟩ := Subroutine.bounded_run MasterRows.machine machine rowEmbed rowResume row_transition _ _ b .accept h1
    have ht := chain (chain (j := 1) h0 (enter_rows _)) h2
    refine ⟨a + 1 + c, ?_, ht⟩
    have hp : 1 ≤ ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) := Nat.mul_pos (by omega) (by omega)
    simp only [Nat.mul_assoc] at ha hb ⊢
    omega
  | halted result =>
    exact ⟨a, Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 40))), h0⟩

theorem run_equiv (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock : Nat)
    (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (MasterTransition.masterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) (encodeMachineState state) later)) :
    ∃ k, k ≤ 40 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = outputState state ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape (outputTape M state bits clock later) := by
  obtain ⟨k, hk, ht⟩ := run M state bits clock later
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

def visitMachine : TM 110 := seq MasterRoute.visit machine

theorem visit_run (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock spare index : Nat)
    (data : List Symbol) (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1) :
    ∃ k, k ≤ 110 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) ∧
      steps visitMachine ⟨.running visitMachine.start,
        InstanceNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits spare index clock
          (RetainedStart.stateFrame (encodeMachineState state)) data⟩ k =
        ⟨liftStateRight 21 (outputState state), outputTape M state bits clock
          (MasterRoute.continuation spare index clock L.bound L.gap L.used bits L.word data)⟩ := by
  have hp : instanceCode.parse (instanceCode.encode (⟨n, M⟩, bits, clock)) = some ((⟨n, M⟩, bits, clock), []) := by
    simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) []
  obtain ⟨i, hi, h0⟩ := L.visit_run bits spare index clock (RetainedStart.stateFrame (encodeMachineState state)) data hc
    (InstanceNavigation.parsed_length _ bits clock M hp)
  obtain ⟨j, hj, h1⟩ := run M state bits clock (MasterRoute.continuation spare index clock L.bound L.gap L.used bits L.word data)
  obtain ⟨k, hk, ht⟩ := seq_bounded_prefix MasterRoute.visit machine _ _ _ i j (outputState state) h0 h1
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hn : N + 1 ≤ N + 5 := by omega
  have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hn) hn
  refine ⟨k, ?_, ht⟩
  change k ≤ 110 * (N + 5) * (N + 5)
  change i ≤ 70 * (N + 5) * (N + 5) at hi
  change j ≤ 40 * (N + 1) * (N + 1) at hj
  simp only [Nat.mul_assoc] at hb hi hj ⊢
  omega

/-- Re-enter the visited selector after an earlier state replacement has
left an equivalent exterior blank tail. -/
theorem visit_equiv (M : EffNTM n) (state : MachineState n) (bits : BitString) (clock spare index : Nat)
    (data : List Symbol) (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (input : Tape) (hp : TapeEquiv input
      (InstanceNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits spare index clock
        (RetainedStart.stateFrame (encodeMachineState state)) data)) :
    ∃ k, k ≤ 110 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) ∧
      (steps visitMachine ⟨.running visitMachine.start, input⟩ k).state = liftStateRight 21 (outputState state) ∧
      TapeEquiv (steps visitMachine ⟨.running visitMachine.start, input⟩ k).tape
        (outputTape M state bits clock (MasterRoute.continuation spare index clock L.bound L.gap L.used bits L.word data)) := by
  obtain ⟨k, hk, ht⟩ := visit_run M state bits clock spare index data L hc
  have he := steps_TapeEquiv visitMachine (.running visitMachine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

def rawMachine : TM 1135 := seq InstanceStart.machine visitMachine

/-- The protected selector is connected to the raw initializer, including
actual nonzero start states and the installed physical return address. -/
theorem raw_run (M : EffNTM n) (bits : BitString) (clock : Nat) :
    ∃ (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock))) (k : Nat),
      k ≤ 154000 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) ∧
      steps rawMachine (initConfig rawMachine (instanceCode.encode (⟨n, M⟩, bits, clock))) k =
        ⟨liftStateRight 1025 (liftStateRight 21 (outputState (.running M.start))), MasterRows.cursor M M.start bits clock
          (MasterRoute.continuation clock (clock + 1) clock L.bound L.gap L.used bits L.word
            (RegisteredWindow.windowData bits clock))⟩ := by
  have hp : instanceCode.parse (instanceCode.encode (⟨n, M⟩, bits, clock)) = some ((⟨n, M⟩, bits, clock), []) := by
    simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) []
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout _ bits clock M hp
  obtain ⟨i, hi, h0⟩ := InstanceStart.parsed_run _ bits clock M hp
  rw [InstanceNavigation.initial_tape] at h0
  have hl := InstanceNavigation.parsed_length _ bits clock M hp
  obtain ⟨j, hj, h1⟩ := visit_run M (.running M.start) bits clock clock (clock + 1)
    (RegisteredWindow.windowData bits clock) L (by omega)
  obtain ⟨k, hk, ht⟩ := seq_bounded_prefix InstanceStart.machine visitMachine _ _ _ i j
    (liftStateRight 21 (outputState (.running M.start))) h0 h1
  refine ⟨L, k, ?_, ht⟩
  rw [InstanceStart.timePolynomial_eval] at hi
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hs := Nat.mul_le_mul_left ((N + 5) * (N + 5)) (show 1 ≤ N + 5 by omega)
  change k ≤ 154000 * (N + 5) * (N + 5) * (N + 5)
  change i ≤ 153000 * (N + 5) * (N + 5) * (N + 5) at hi
  change j ≤ 110 * (N + 5) * (N + 5) at hj
  simp only [Nat.mul_one, Nat.mul_assoc] at hi hj hs ⊢
  omega

end PNP.Complexity.ClassifiedRows
