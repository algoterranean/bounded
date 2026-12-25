import PNP.Complexity.SymbolLists
import PNP.Complexity.CertificateNavigation

/-! Read the actual indexed simulated cell and select its transition list
through the protected certificate field. The field remains binary and is
preserved. The original encoded clock and physical remaining clock have
separate parameters throughout the represented-tape contract. -/

namespace PNP.Complexity.CertificateLists

open PNP.Strings PNP.TM Encoding SegmentScan Tape UniversalBoundedNP

def visitMachine : TM 113 := seq CertificateRoute.visit ClassifiedRows.machine

theorem row_visit_run_runtime (M : EffNTM n) (state : MachineState n) (bits cert : BitString)
    (clock remaining spent spare index : Nat) (data : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ k, k ≤ 111 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps visitMachine ⟨.running visitMachine.start,
        CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare index remaining spent
          (RetainedStart.stateFrame (encodeMachineState state)) data⟩ k =
        ⟨liftStateRight 24 (ClassifiedRows.outputState state), ClassifiedRows.outputTape M state bits clock
          (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data)⟩ := by
  obtain ⟨a, ha, h0⟩ := CertificateNavigation.visit_run_runtime L bits cert spare index remaining spent
    (RetainedStart.stateFrame (encodeMachineState state)) data hc hl
  obtain ⟨b, hb, h1⟩ := ClassifiedRows.run M state bits clock
    (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data)
  obtain ⟨k, hk, ht⟩ := seq_bounded_prefix CertificateRoute.visit ClassifiedRows.machine _ _ _ a b
    (ClassifiedRows.outputState state) h0 h1
  refine ⟨k, ?_, ht⟩
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (show N + 1 ≤ N + 5 by omega)) (show N + 1 ≤ N + 5 by omega)
  change a ≤ 71 * (N + 5) * (N + 5) + cert.length at ha
  change b ≤ 40 * (N + 1) * (N + 1) at hb
  change k ≤ 111 * (N + 5) * (N + 5) + cert.length
  simp only [Nat.mul_assoc] at ha hb hm ⊢
  omega

theorem row_visit_run (M : EffNTM n) (state : MachineState n) (bits cert : BitString)
    (clock remaining spare index : Nat) (data : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ k, k ≤ 111 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps visitMachine ⟨.running visitMachine.start,
        CertificateNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare index remaining
          (RetainedStart.stateFrame (encodeMachineState state)) data⟩ k =
        ⟨liftStateRight 24 (ClassifiedRows.outputState state), ClassifiedRows.outputTape M state bits clock
          (CertificateRoute.continuation spare index remaining L.bound L.gap L.used bits cert L.word data)⟩ := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    row_visit_run_runtime M state bits cert clock remaining 0 spare index data L hc hl

def readEmbed (q : Fin 172) : Fin 655 := ⟨q.val, by omega⟩
def visitEmbed (s : Symbol) (q : Fin 113) : Fin 655 :=
  ⟨173 + (113 * encodeSymbol s + q.val), by have := encodeSymbol_lt s; omega⟩
def listEmbed (q : Fin 28) : Fin 655 := ⟨625 + q.val, by omega⟩
def selected : Fin 655 := listEmbed SymbolLists.done

def readResume : HaltState → MachineState 655
  | .accept => .running 172
  | .reject => .halted .reject

def outputState : MachineState n → MachineState 655
  | .running _ => .running selected
  | .halted .accept => .running 653
  | .halted .reject => .running 654

def machine : TM 655 where
  start := readEmbed (IndexedCell.machine id).start
  transition := fun q s =>
    if h : q.val < 172 then
      let tr := (IndexedCell.machine id).transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState readEmbed readResume tr.nextState, tr.write, tr.move⟩
    else if q.val = 172 then
      ⟨.running (visitEmbed s visitMachine.start), .mark, .stay⟩
    else if h' : q.val < 625 then
      let saved := (decodeSymbol ((q.val - 173) / 113)).getD .blank
      let p := (q.val - 173) % 113
      if p = 112 then ⟨.running (listEmbed (SymbolLists.symbolEntry saved)), s, .stay⟩
      else if p = 57 then ⟨.running 653, s, .stay⟩
      else if p = 58 then ⟨.running 654, s, .stay⟩
      else
        let tr := visitMachine.transition ⟨p, by omega⟩ s
        ⟨Subroutine.mapState (visitEmbed saved) MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if h'' : q.val < 653 then
      let tr := SymbolLists.machine.transition ⟨q.val - 625, by omega⟩ s
      ⟨Subroutine.mapState listEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

theorem read_transition (q : Fin 172) (s : Symbol) :
    machine.transition (readEmbed q) s =
      ⟨Subroutine.mapState readEmbed readResume ((IndexedCell.machine id).transition q s).nextState,
        ((IndexedCell.machine id).transition q s).write, ((IndexedCell.machine id).transition q s).move⟩ := by
  simp [machine, readEmbed, q.isLt]

set_option maxRecDepth 16384 in
theorem visit_transition (saved : Symbol) (q : Fin 113) (s : Symbol) (next : Fin 113)
    (hn : (visitMachine.transition q s).nextState = .running next) :
    machine.transition (visitEmbed saved q) s =
      ⟨.running (visitEmbed saved next), (visitMachine.transition q s).write,
        (visitMachine.transition q s).move⟩ := by
  have h109 : q.val ≠ 112 := by
    intro h
    have he : q = ⟨112, by decide⟩ := Fin.ext h
    subst q
    have ht : (visitMachine.transition ⟨112, by decide⟩ s).nextState = .halted .reject := rfl
    rw [hn] at ht; cases ht
  have h54 : q.val ≠ 57 := by
    intro h
    have he : q = ⟨57, by decide⟩ := Fin.ext h
    subst q
    have ht : (visitMachine.transition ⟨57, by decide⟩ s).nextState = .halted .reject := rfl
    rw [hn] at ht; cases ht
  have h55 : q.val ≠ 58 := by
    intro h
    have he : q = ⟨58, by decide⟩ := Fin.ext h
    subst q
    have ht : (visitMachine.transition ⟨58, by decide⟩ s).nextState = .halted .reject := rfl
    rw [hn] at ht; cases ht
  have hm : (113 * encodeSymbol saved + q.val) % 113 = q.val := by omega
  have hd : (113 * encodeSymbol saved + q.val) / 113 = encodeSymbol saved := by omega
  have hb : 173 + (113 * encodeSymbol saved + q.val) < 625 := by have := encodeSymbol_lt saved; omega
  unfold machine
  dsimp only [visitEmbed]
  simp only [show ¬ 173 + (113 * encodeSymbol saved + q.val) < 172 by omega,
    show ¬ 173 + (113 * encodeSymbol saved + q.val) = 172 by omega, hb, ↓reduceDIte, ↓reduceIte,
    Nat.add_sub_cancel_left, hm, hd, encodeSymbol_decode, Option.getD_some, h109, h54, h55,
    Fin.eta]
  rw [hn]
  rfl

theorem list_transition (q : Fin 28) (s : Symbol) :
    machine.transition (listEmbed q) s =
      ⟨Subroutine.mapState listEmbed MachineState.halted (SymbolLists.machine.transition q s).nextState,
        (SymbolLists.machine.transition q s).write, (SymbolLists.machine.transition q s).move⟩ := by
  simp [machine, listEmbed, show ¬ 625 + q.val < 172 by omega, show ¬ 625 + q.val = 172 by omega,
    show ¬ 625 + q.val < 625 by omega, show 625 + q.val < 653 by omega]

theorem observe_step (index : Nat) (s : Symbol) (older rest : List Symbol) :
    step machine ⟨.running 172, IndexedCell.outputTape index s older rest⟩ =
      ⟨.running (visitEmbed s visitMachine.start), CountedAccess.layout index 0 older rest⟩ := by
  cases s <;> rfl

def visitExit : MachineState n → Fin 113
  | .running _ => ⟨112, by decide⟩
  | .halted .accept => ⟨57, by decide⟩
  | .halted .reject => ⟨58, by decide⟩

theorem visit_exit (state : MachineState n) :
    liftStateRight 24 (ClassifiedRows.outputState state) = .running (visitExit state) := by
  cases state with
  | running q => rfl
  | halted result => cases result <;> rfl

def continuation (state : MachineState n) (s : Symbol) : MachineState 655 :=
  match state with
  | .running _ => .running (listEmbed (SymbolLists.symbolEntry s))
  | .halted result => outputState (.halted (n := n) result)

set_option maxRecDepth 16384 in
theorem dispatch_step (state : MachineState n) (s : Symbol) (tape : Tape) :
    step machine ⟨.running (visitEmbed s (visitExit state)), tape⟩ = ⟨continuation state s, tape⟩ := by
  have ht (head : Symbol) : machine.transition (visitEmbed s (visitExit state)) head =
      ⟨continuation state s, head, .stay⟩ := by
    cases state with
    | running q =>
      cases s <;> dsimp only [visitEmbed, visitExit, continuation, SymbolLists.symbolEntry,
        SymbolLists.entry, SymbolLists.done, listEmbed, encodeSymbol] <;> rfl
    | halted result =>
      cases result <;> cases s <;> dsimp only [visitEmbed, visitExit, continuation, outputState, encodeSymbol] <;> rfl
  simp only [step, ht, Tape.read, Tape.write, applyMove]


def outputTape (M : EffNTM n) (state : MachineState n) (s : Symbol) (bits : BitString)
    (clock : Nat) (later : List Symbol) : Tape :=
  match state with
  | .running q => SymbolLists.cursor M q s bits clock later
  | .halted result => ClassifiedRows.outputTape M (.halted result) bits clock later

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

/-- The symbol is held in four copies of the same visit/row controller,
then dispatched into zero, one, two, or three restoring list traversals. -/
theorem visit_run_runtime (M : EffNTM n) (state : MachineState n) (s : Symbol) (bits cert : BitString)
    (clock remaining spent spare index : Nat) (data : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ k, k ≤ 114 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps machine ⟨.running (visitEmbed s visitMachine.start),
        CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare index remaining spent
          (RetainedStart.stateFrame (encodeMachineState state)) data⟩ k =
        ⟨outputState state, outputTape M state s bits clock
          (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data)⟩ := by
  obtain ⟨a, ha, h0⟩ := row_visit_run_runtime M state bits cert clock remaining spent spare index data L hc hl
  rw [visit_exit] at h0
  have hs := Subroutine.steps_running visitMachine machine (visitEmbed s) (visit_transition s) _ a
    (visitExit state) (congrArg Config.state h0)
  rw [h0] at hs
  have ht := chain (j := 1) hs (dispatch_step state s _)
  cases state with
  | running q =>
    obtain ⟨b, hb, h1⟩ := SymbolLists.master_run M q s bits clock
      (CertificateRoute.continuation spare index remaining L.bound (L.gap + spent) L.used bits cert L.word data)
    have hu := Subroutine.steps_running SymbolLists.machine machine listEmbed (by
      intro q s next hn; rw [list_transition, hn]; rfl) _ b SymbolLists.done (congrArg Config.state h1)
    rw [h1] at hu
    refine ⟨a + 1 + b, ?_, chain ht hu⟩
    let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
    have hb' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show N ≤ N + 5 by omega)) (show N ≤ N + 5 by omega)
    have hp : 1 ≤ (N + 5) * (N + 5) := Nat.mul_pos (by omega) (by omega)
    change a ≤ 111 * (N + 5) * (N + 5) + cert.length at ha
    change b ≤ 2 * N * N at hb
    change a + 1 + b ≤ 114 * (N + 5) * (N + 5) + cert.length
    simp only [Nat.mul_assoc] at ha hb hb' ⊢
    omega
  | halted result =>
    refine ⟨a + 1, ?_, ht⟩
    have hp : 1 ≤ ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) := Nat.mul_pos (by omega) (by omega)
    simp only [Nat.mul_assoc] at ha ⊢
    omega

theorem visit_run (M : EffNTM n) (state : MachineState n) (s : Symbol) (bits cert : BitString)
    (clock remaining spare index : Nat) (data : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + index ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ k, k ≤ 114 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps machine ⟨.running (visitEmbed s visitMachine.start),
        CertificateNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare index remaining
          (RetainedStart.stateFrame (encodeMachineState state)) data⟩ k =
        ⟨outputState state, outputTape M state s bits clock
          (CertificateRoute.continuation spare index remaining L.bound L.gap L.used bits cert L.word data)⟩ := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    visit_run_runtime M state s bits cert clock remaining 0 spare index data L hc hl

/-- The observed symbol is read at the actual unary index. `word` describes
the data preceding that cell; it does not specialize the finite machine. -/
theorem run_runtime (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ k, k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps machine ⟨.running machine.start,
        CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
          (RetainedStart.stateFrame (encodeMachineState state)) (word ++ s :: after)⟩ k =
        ⟨outputState state, outputTape M state s bits clock
          (CertificateRoute.continuation spare word.length remaining L.bound (L.gap + spent) L.used bits cert L.word (word ++ s :: after))⟩ := by
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  let F := PositionRegister.frame spare
    (CertificateNavigation.runtimeControlFrame (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert remaining spent (encodeMachineState state))
  obtain ⟨a, ha, h0⟩ := IndexedCell.run id word s F after
  obtain ⟨b, hb, h1⟩ := Subroutine.bounded_run (IndexedCell.machine id) machine readEmbed readResume
    read_transition _ _ a .accept h0
  have h2 := observe_step word.length s F (word ++ s :: after)
  obtain ⟨c, hc', h3⟩ := visit_run_runtime M state s bits cert clock remaining spent spare word.length (word ++ s :: after) L hc hl
  refine ⟨b + 1 + c, ?_, chain (chain (j := 1) h1 h2) h3⟩
  have hi : word.length ≤ 2 * N + 1 := by exact Nat.le_trans (Nat.le_add_left _ _) hc
  have hi' := IndexedCell.time_mono hi
  have hi'' : IndexedCell.time word.length ≤ 10 * (2 * N + 1) * (2 * N + 1) + 22 * (2 * N + 1) + 13 := by
    simpa only [IndexedCell.time_eq (2 * N + 1)] using hi'
  change c ≤ 114 * (N + 5) * (N + 5) + cert.length at hc'
  change b + 1 + c ≤ 161 * (N + 5) * (N + 5) + cert.length
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm] at hi'' hc' ⊢
  omega

theorem run (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ k, k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps machine ⟨.running machine.start,
        CertificateNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining
          (RetainedStart.stateFrame (encodeMachineState state)) (word ++ s :: after)⟩ k =
        ⟨outputState state, outputTape M state s bits clock
          (CertificateRoute.continuation spare word.length remaining L.bound L.gap L.used bits cert L.word (word ++ s :: after))⟩ := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    run_runtime M state bits cert clock remaining 0 spare word s after L hc hl

theorem run_equiv_runtime (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input
      (CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
        (RetainedStart.stateFrame (encodeMachineState state)) (word ++ s :: after))) :
    ∃ k, k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = outputState state ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (outputTape M state s bits clock
          (CertificateRoute.continuation spare word.length remaining L.bound (L.gap + spent) L.used bits cert L.word (word ++ s :: after))) := by
  obtain ⟨k, hk, ht⟩ := run_runtime M state bits cert clock remaining spent spare word s after L hc hl
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

theorem run_equiv (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input
      (CertificateNavigation.registerTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining
        (RetainedStart.stateFrame (encodeMachineState state)) (word ++ s :: after))) :
    ∃ k, k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = outputState state ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (outputTape M state s bits clock
          (CertificateRoute.continuation spare word.length remaining L.bound L.gap L.used bits cert L.word (word ++ s :: after))) := by
  simpa only [CertificateNavigation.runtime_zero, Nat.add_zero] using
    run_equiv_runtime M state bits cert clock remaining 0 spare word s after L hc hl input hp

/-- Relate the physical lookup directly to the existing semantic tape
representation. The selected symbol is the represented tape's actual head. -/
theorem represented_run_runtime (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining spent capacity : Nat)
    (semanticOlder : List Symbol) (semantic physical : Tape)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : capacity ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hp : WindowRegister.Represents capacity
      (CertificateNavigation.runtimeControlFrame (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert remaining spent (encodeMachineState state))
      semanticOlder semantic physical) :
    ∃ spare before k, spare + before.length = capacity ∧
      semantic.left = before ++ .mark :: semanticOlder ∧
      k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps machine ⟨.running machine.start, physical⟩ k =
        ⟨outputState state, outputTape M state semantic.head bits clock
          (CertificateRoute.continuation spare before.length remaining L.bound (L.gap + spent) L.used bits cert L.word
            (before.reverse ++ semantic.head :: semantic.right))⟩ := by
  obtain ⟨spare, before, hcap, hleft, hphysical⟩ := hp
  obtain ⟨k, hk, ht⟩ := run_runtime M state bits cert clock remaining spent spare before.reverse semantic.head semantic.right L
    (by simpa only [List.length_reverse, hcap] using hc) hl
  refine ⟨spare, before, k, hcap, hleft, hk, ?_⟩
  rw [hphysical]
  simpa only [List.length_reverse] using ht

theorem represented_run (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining capacity : Nat)
    (semanticOlder : List Symbol) (semantic physical : Tape)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : capacity ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hp : WindowRegister.Represents capacity
      (CertificateNavigation.controlFrame (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert remaining (encodeMachineState state))
      semanticOlder semantic physical) :
    ∃ spare before k, spare + before.length = capacity ∧
      semantic.left = before ++ .mark :: semanticOlder ∧
      k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps machine ⟨.running machine.start, physical⟩ k =
        ⟨outputState state, outputTape M state semantic.head bits clock
          (CertificateRoute.continuation spare before.length remaining L.bound L.gap L.used bits cert L.word
            (before.reverse ++ semantic.head :: semantic.right))⟩ := by
  simpa only [Nat.add_zero] using
    represented_run_runtime M state bits cert clock remaining 0 capacity semanticOlder semantic physical L hc hl hp


def rawMachine : TM 1697 := seq CertificateInit.machine machine

theorem raw_run (M : EffNTM n) (bits cert : BitString) (clock : Nat) :
    ∃ (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock))) (k : Nat),
      k ≤ CertificateInit.time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length +
        161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
          ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      steps rawMachine (initConfig rawMachine (encodeSD (instanceCode.encode (⟨n, M⟩, bits, clock)) cert)) k =
        ⟨liftStateRight 1042 (outputState (.running M.start)), SymbolLists.cursor M M.start (initTape bits).head bits clock
          (CertificateRoute.continuation clock (clock + 1) clock L.bound L.gap L.used bits cert L.word
            (RegisteredWindow.windowData bits clock))⟩ := by
  let encoded := instanceCode.encode (⟨n, M⟩, bits, clock)
  have hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), []) := by
    simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) []
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout encoded bits clock M hp
  obtain ⟨a, ha, h0⟩ := CertificateInit.parsed_run encoded bits cert clock M hp
  rw [CertificateNavigation.initial_tape] at h0
  let S := TapeWindow.tape bits clock (CertificateNavigation.controlFrame encoded bits cert clock M.start.val) []
  have hdata : RegisteredWindow.windowData bits clock =
      List.replicate (clock + 1) .blank ++ S.head :: S.right := by
    have hr : S.head :: S.right = bits.map bitToSymbol ++ List.replicate (clock + 1) .blank ++ [.mark] := by
      cases bits <;> rfl
    simp only [RegisteredWindow.windowData, hr, List.append_assoc]
  have hl := InstanceNavigation.parsed_length encoded bits clock M hp
  change clock + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length at hl
  obtain ⟨b, hb, h1⟩ := run M (.running M.start) bits cert clock clock clock
    (List.replicate (clock + 1) .blank) S.head S.right L (by simp only [List.length_replicate]; omega) hl
  have hs : S.head = (initTape bits).head := by cases bits <;> rfl
  simp only [List.length_replicate] at h1
  rw [← hdata, hs] at h1
  obtain ⟨k, hk, ht⟩ := seq_bounded_prefix CertificateInit.machine machine _ _ _ a b
    (outputState (.running M.start)) h0 h1
  dsimp only [encoded] at ha
  exact ⟨L, k, by omega, ht⟩

theorem short_bound (length certLength : Nat) (hc : certLength ≤ length * length + length) :
    161 * (length + 5) * (length + 5) + certLength ≤ 162 * (length + 5) * (length + 5) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem raw_short_run (M : EffNTM n) (bits cert : BitString) (clock : Nat)
    (hc : cert.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length *
      (instanceCode.encode (⟨n, M⟩, bits, clock)).length + (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    ∃ (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock))) (k : Nat),
      k ≤ 154000 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
        ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) ∧
      steps rawMachine (initConfig rawMachine (encodeSD (instanceCode.encode (⟨n, M⟩, bits, clock)) cert)) k =
        ⟨liftStateRight 1042 (outputState (.running M.start)), SymbolLists.cursor M M.start (initTape bits).head bits clock
          (CertificateRoute.continuation clock (clock + 1) clock L.bound L.gap L.used bits cert L.word
            (RegisteredWindow.windowData bits clock))⟩ := by
  obtain ⟨L, k, hk, ht⟩ := raw_run M bits cert clock
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  have hi := CertificateInit.short_time N cert.length hc
  have hr := short_bound N cert.length hc
  have hq := Nat.mul_le_mul_left ((N + 5) * (N + 5)) (show 1 ≤ N + 5 by omega)
  change k ≤ CertificateInit.time N cert.length + 161 * (N + 5) * (N + 5) + cert.length at hk
  refine ⟨L, k, ?_, ht⟩
  change k ≤ 154000 * (N + 5) * (N + 5) * (N + 5)
  simp only [Nat.mul_one, Nat.mul_assoc] at hk hi hr hq ⊢
  omega

end PNP.Complexity.CertificateLists
