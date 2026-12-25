import PNP.Complexity.CertificateLoading
import PNP.Complexity.HaltControl
import PNP.Complexity.CertificateAction

/-! One finite replay controller observes the represented cell, selects its
actual choice list, consumes and decodes the certificate index, debits the
physical clock, and executes the decoded action. Classified halt states
enter the complete halt-suffix controller. Running success remains a running
exit for the future iteration controller. -/
namespace PNP.Complexity.ReplayStep
open PNP.Strings PNP.TM Tape Encoding UniversalBoundedNP

def observeEmbed (q : Fin 655) : Fin 2508 := ⟨q.val, by omega⟩
def loadEmbed (q : Fin 455) : Fin 2508 := ⟨655 + q.val, by omega⟩
def actionEmbed (q : Fin 1308) : Fin 2508 := ⟨1110 + q.val, by omega⟩
def haltEmbed (q : Fin 90) : Fin 2508 := ⟨2418 + q.val, by omega⟩
def loadExit (r : Fin 12) : Fin 455 := ⟨223 + 21 * r.val, by omega⟩
def done (r : Fin 12) : Fin 2508 := actionEmbed (ClockedTapeAction.done r)

def machine : TM 2508 where
  start := observeEmbed CertificateLists.machine.start
  transition := fun q s =>
    if h : q.val < 655 then
      if q.val < 652 then
        let tr := CertificateLists.machine.transition ⟨q.val, h⟩ s
        ⟨Subroutine.mapState observeEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
      else if q.val = 652 then ⟨.running (loadEmbed CertificateLoading.choiceMachine.start), s, .stay⟩
      else if q.val = 653 then ⟨.running (haltEmbed (HaltControl.entry .accept)), s, .stay⟩
      else ⟨.running (haltEmbed (HaltControl.entry .reject)), s, .stay⟩
    else if h : q.val < 1110 then
      let p := q.val - 655
      if hd : 223 ≤ p ∧ (p - 223) % 21 = 0 then
        ⟨.running (actionEmbed (ClockedTapeAction.entry ⟨(p - 223) / 21, by omega⟩)), s, .stay⟩
      else
        let tr := CertificateLoading.choiceMachine.transition ⟨p, by omega⟩ s
        ⟨Subroutine.mapState loadEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if h : q.val < 2418 then
      let tr := ClockedTapeAction.machine.transition ⟨q.val - 1110, by omega⟩ s
      ⟨Subroutine.mapState actionEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else
      let tr := HaltControl.machine.transition ⟨q.val - 2418, by omega⟩ s
      ⟨Subroutine.mapState haltEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩

set_option maxRecDepth 32768 in
theorem observe_transition (q : Fin 655) (s : Symbol) (next : Fin 655)
    (hn : (CertificateLists.machine.transition q s).nextState = .running next) :
    machine.transition (observeEmbed q) s =
      ⟨.running (observeEmbed next), (CertificateLists.machine.transition q s).write,
        (CertificateLists.machine.transition q s).move⟩ := by
  have hq : q.val < 652 := by
    by_cases h : q.val < 652
    · exact h
    exfalso
    have hh : q.val = 652 ∨ q.val = 653 ∨ q.val = 654 := by omega
    rcases hh with hh | hh | hh
    · have he : q = ⟨652, by decide⟩ := Fin.ext hh
      subst q
      have ht : (CertificateLists.machine.transition ⟨652, by decide⟩ s).nextState = .halted .reject := rfl
      rw [hn] at ht
      cases ht
    · have he : q = ⟨653, by decide⟩ := Fin.ext hh
      subst q
      have ht : (CertificateLists.machine.transition ⟨653, by decide⟩ s).nextState = .halted .reject := rfl
      rw [hn] at ht
      cases ht
    · have he : q = ⟨654, by decide⟩ := Fin.ext hh
      subst q
      have ht : (CertificateLists.machine.transition ⟨654, by decide⟩ s).nextState = .halted .reject := rfl
      rw [hn] at ht
      cases ht
  simp only [machine, observeEmbed, q.isLt, hq, ↓reduceDIte, ↓reduceIte, Fin.eta, hn, Subroutine.mapState]

theorem load_dispatch (r : Fin 12) : CertificateLoading.dispatch r = .running (loadExit r) :=
  CertificateLoading.dispatch_state r

set_option maxRecDepth 32768 in
theorem load_transition (q : Fin 455) (s : Symbol)
    (hn : (CertificateLoading.choiceMachine.transition q s).nextState ≠ .halted .accept) :
    machine.transition (loadEmbed q) s =
      ⟨Subroutine.mapState loadEmbed MachineState.halted (CertificateLoading.choiceMachine.transition q s).nextState,
        (CertificateLoading.choiceMachine.transition q s).write, (CertificateLoading.choiceMachine.transition q s).move⟩ := by
  have hd : ¬ (223 ≤ q.val ∧ (q.val - 223) % 21 = 0) := by
    intro h
    let r : Fin 12 := ⟨(q.val - 223) / 21, by omega⟩
    have he : q = loadExit r := Fin.ext (by dsimp only [loadExit, r]; omega)
    have ht := congrArg Config.state (CertificateLoading.dispatch_step r ⟨[], s, []⟩)
    rw [load_dispatch, ← he] at ht
    exact hn ht
  simp only [machine, loadEmbed, show ¬ 655 + q.val < 655 by omega,
    show 655 + q.val < 1110 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hd, Fin.eta]

theorem load_running (q : Fin 455) (s : Symbol) (next : Fin 455)
    (hn : (CertificateLoading.choiceMachine.transition q s).nextState = .running next) :
    machine.transition (loadEmbed q) s =
      ⟨.running (loadEmbed next), (CertificateLoading.choiceMachine.transition q s).write,
        (CertificateLoading.choiceMachine.transition q s).move⟩ := by
  rw [load_transition q s (by rw [hn]; intro h; cases h), hn]
  rfl

theorem load_reject (q : Fin 455) (s : Symbol)
    (hn : (CertificateLoading.choiceMachine.transition q s).nextState = .halted .reject) :
    machine.transition (loadEmbed q) s =
      ⟨.halted .reject, (CertificateLoading.choiceMachine.transition q s).write,
        (CertificateLoading.choiceMachine.transition q s).move⟩ := by
  rw [load_transition q s (by rw [hn]; intro h; cases h), hn]
  rfl

theorem action_transition (q : Fin 1308) (s : Symbol) :
    machine.transition (actionEmbed q) s =
      ⟨Subroutine.mapState actionEmbed MachineState.halted (ClockedTapeAction.machine.transition q s).nextState,
        (ClockedTapeAction.machine.transition q s).write, (ClockedTapeAction.machine.transition q s).move⟩ := by
  simp [machine, actionEmbed, show ¬ 1110 + q.val < 655 by omega,
    show ¬ 1110 + q.val < 1110 by omega, show 1110 + q.val < 2418 by omega]

theorem halt_transition (q : Fin 90) (s : Symbol) :
    machine.transition (haltEmbed q) s =
      ⟨Subroutine.mapState haltEmbed MachineState.halted (HaltControl.machine.transition q s).nextState,
        (HaltControl.machine.transition q s).write, (HaltControl.machine.transition q s).move⟩ := by
  simp [machine, haltEmbed, show ¬ 2418 + q.val < 655 by omega,
    show ¬ 2418 + q.val < 1110 by omega, show ¬ 2418 + q.val < 2418 by omega]

theorem select_step (q : Fin n) (tape : Tape) :
    step machine (Subroutine.mapConfig observeEmbed MachineState.halted
      ⟨CertificateLists.outputState (.running q), tape⟩) =
        ⟨.running (loadEmbed CertificateLoading.choiceMachine.start), tape⟩ := by
  have ht (s : Symbol) : machine.transition (observeEmbed CertificateLists.selected) s =
      ⟨.running (loadEmbed CertificateLoading.choiceMachine.start), s, .stay⟩ := rfl
  simp only [Subroutine.mapConfig, CertificateLists.outputState, Subroutine.mapState, step, ht,
    Tape.read, Tape.write, applyMove]

set_option maxRecDepth 32768 in
theorem halt_step (result : HaltState) (tape : Tape) :
    step machine (Subroutine.mapConfig observeEmbed MachineState.halted
      ⟨CertificateLists.outputState (.halted (n := n) result), tape⟩) =
        ⟨.running (haltEmbed (HaltControl.entry result)), tape⟩ := by
  have ht (s : Symbol) : machine.transition (observeEmbed (if result = .accept then 653 else 654)) s =
      ⟨.running (haltEmbed (HaltControl.entry result)), s, .stay⟩ := by cases result <;> rfl
  have he : Subroutine.mapConfig observeEmbed MachineState.halted
      (⟨CertificateLists.outputState (.halted (n := n) result), tape⟩ : Config 655) =
        ⟨.running (observeEmbed (if result = .accept then 653 else 654)), tape⟩ := by cases result <;> rfl
  rw [he]
  simp only [step, ht, Tape.read, Tape.write, applyMove]

theorem action_step (r : Fin 12) (tape : Tape) :
    step machine ⟨.running (loadEmbed (loadExit r)), tape⟩ =
      ⟨.running (actionEmbed (ClockedTapeAction.entry r)), tape⟩ := by
  have hb : 655 + (223 + 21 * r.val) < 1110 := by omega
  have he : (21 * r.val) / 21 = r.val := by omega
  have hm : (21 * r.val) % 21 = 0 := by omega
  simp only [step, machine, loadEmbed, loadExit, show ¬ 655 + (223 + 21 * r.val) < 655 by omega,
    hb, ↓reduceDIte, Nat.add_sub_cancel_left, show 223 ≤ 223 + 21 * r.val by omega, hm,
    true_and, he, Fin.eta, Tape.read, Tape.write, applyMove]

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]


def decodeTime (size certLength : Nat) : Nat := CertificateLoading.time size certLength +
  333 * (size + 5) * (size + 5) + 2 * certLength + 2

def time (size certLength : Nat) : Nat := decodeTime size certLength + 50 * (size + 5) * (size + 5)

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by rw [steps_add, h, g]

def observeExit : MachineState n → Fin 655
  | .running _ => CertificateLists.selected
  | .halted .accept => 653
  | .halted .reject => 654

theorem observe_exit (state : MachineState n) : CertificateLists.outputState state = .running (observeExit state) := by
  cases state with
  | running q => rfl
  | halted result => cases result <;> rfl

theorem observe_run (M : EffNTM n) (state : MachineState n) (bits cert : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
      (RetainedStart.stateFrame (encodeMachineState state)) (word ++ s :: after))) :
    ∃ k, k ≤ 161 * ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) *
      ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5) + cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .running (observeEmbed (observeExit state)) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateLists.outputTape M state s bits clock
          (CertificateRoute.continuation spare word.length remaining L.bound (L.gap + spent) L.used bits cert L.word (word ++ s :: after))) := by
  obtain ⟨k, hk, hs, ht⟩ := CertificateLists.run_equiv_runtime M state bits cert clock remaining spent spare word s after L hc hl input hp
  rw [observe_exit] at hs
  have hu := Subroutine.steps_running CertificateLists.machine machine observeEmbed observe_transition _ k (observeExit state) hs
  change steps machine ⟨.running machine.start, input⟩ k = _ at hu
  exact ⟨k, hk, by rw [hu]; exact congrArg (Subroutine.mapState observeEmbed MachineState.halted) hs, by rw [hu]; exact ht⟩

/-- Actual observed selection and certificate loading reach the clock/action
entry with the selected instruction in finite control and next state on tape. -/
theorem decode_run (M : EffNTM n) (q : Fin n) (bits cert rest : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hchoices : M.choices q s = pre ++ tr :: post) (hparse : PrefixCode.parseNat cert = some (pre.length, rest))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
      (RetainedStart.stateFrame q.val) (word ++ s :: after))) :
    ∃ k, k ≤ decodeTime (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .running (actionEmbed (ClockedTapeAction.entry (RemoteTransition.instruction tr.write tr.move))) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits
          (rest ++ List.replicate (pre.length + 1) true) spare word.length remaining spent
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) (word ++ s :: after)) := by
  obtain ⟨a, ha, hs, ht⟩ := observe_run M (.running q) bits cert clock remaining spent spare word s after L hc hl input hp
  let middle := (steps machine ⟨.running machine.start, input⟩ a).tape
  have h0 := chain (j := 1) (config_eq hs) (select_step q middle)
  obtain ⟨b, hb, hu, he⟩ := CertificateLoading.choice_run_runtime M q s bits cert rest clock remaining spent L
    spare word.length pre tr post (word ++ s :: after) middle hchoices hparse hc hl ht
  let r := RemoteTransition.instruction tr.write tr.move
  rw [load_dispatch] at hu
  have h1 := Subroutine.steps_running CertificateLoading.choiceMachine machine loadEmbed load_running _ b (loadExit r) hu
  rw [config_eq hu] at h1
  have h2 := chain (j := 1) (chain h0 h1) (action_step r _)
  exact ⟨a + 1 + b + 1, by simp only [decodeTime, Nat.mul_assoc] at ha hb ⊢; omega, congrArg Config.state h2, by rw [h2]; exact he⟩

/-- Complete successful running branch: next state, clock, gap, certificate,
position and semantic tape all advance in the same fixed machine. -/
theorem running_run (M : EffNTM n) (q : Fin n) (bits cert rest : BitString) (clock remaining spent spare : Nat)
    (before : List Symbol) (s : Symbol) (after semanticOlder : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hchoices : M.choices q s = pre ++ tr :: post) (hparse : PrefixCode.parseNat cert = some (pre.length, rest))
    (hc : spare + before.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + 1 + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (hf : IndexedTapeStep.Fits tr.move spare before after) (input : Tape)
    (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare before.length (remaining + 1) spent
      (RetainedStart.stateFrame q.val) (before.reverse ++ s :: after))) :
    ∃ k spare' before' s' after', k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      spare' + before'.length = spare + before.length ∧
      IndexedTapeStep.view before' s' after' semanticOlder =
        applyMove ((IndexedTapeStep.view before s after semanticOlder).write tr.write) tr.move ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .running (done (RemoteTransition.instruction tr.write tr.move)) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits
          (rest ++ List.replicate (pre.length + 1) true) spare' before'.length remaining (spent + 1)
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) (before'.reverse ++ s' :: after')) := by
  obtain ⟨a, ha, hs, ht⟩ := decode_run M q bits cert rest clock (remaining + 1) spent spare before.reverse s after L pre tr post
    hchoices hparse (by simpa only [List.length_reverse] using hc) hl input (by simpa only [List.length_reverse] using hp)
  simp only [List.length_reverse] at ht
  let middle := (steps machine ⟨.running machine.start, input⟩ a).tape
  let r := RemoteTransition.instruction tr.write tr.move
  obtain ⟨b, spare', before', s', after', hb, hcap, hv, hu, he⟩ := CertificateAction.run r
    (instanceCode.encode (⟨n, M⟩, bits, clock)) bits (rest ++ List.replicate (pre.length + 1) true) spare remaining spent
    before s after (RetainedStart.stateFrame (encodeMachineState tr.nextState)) semanticOlder
    (by simpa only [r, ClockedTapeAction.instruction_move] using hf) middle ht
  have h0 := Subroutine.steps_running ClockedTapeAction.machine machine actionEmbed (by
    intro q s next hn; rw [action_transition, hn]; rfl) _ b (ClockedTapeAction.done r) hu
  rw [config_eq hu] at h0
  have h1 := chain (config_eq hs) h0
  have hb' := CertificateAction.time_bound (instanceCode.encode (⟨n, M⟩, bits, clock)).length spare before.length remaining spent bits hc (by omega)
  refine ⟨a + b, spare', before', s', after', by unfold time; omega, hcap, ?_, congrArg Config.state h1, ?_⟩
  · simpa only [r, ClockedTapeAction.instruction_write, ClockedTapeAction.instruction_move] using hv
  · rw [h1]; exact he


/-- No terminated in-range index means rejection before any clock/action
call, including an empty choice list or an all-ones certificate suffix. -/
theorem invalid_choice (M : EffNTM n) (q : Fin n) (bits cert : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hload : CertificateIndex.load (M.choices q s).length 0 cert = none)
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
      (RetainedStart.stateFrame q.val) (word ++ s :: after))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .reject := by
  obtain ⟨a, ha, hs, ht⟩ := observe_run M (.running q) bits cert clock remaining spent spare word s after L hc hl input hp
  let middle := (steps machine ⟨.running machine.start, input⟩ a).tape
  have h0 := chain (j := 1) (config_eq hs) (select_step q middle)
  obtain ⟨b, hb, hu⟩ := CertificateLoading.choice_reject M q s bits cert clock
    (MasterRoute.continuation spare word.length remaining L.bound (L.gap + spent) L.used bits L.word (word ++ s :: after))
    middle hload ht
  have h1 := Subroutine.steps_reject CertificateLoading.choiceMachine machine loadEmbed load_running load_reject _ b hu
  rw [config_eq hu] at h1
  have h2 := chain h0 h1
  exact ⟨a + 1 + b, by simp only [time, decodeTime, Nat.mul_assoc] at ha hb ⊢; omega, congrArg Config.state h2⟩

/-- An otherwise valid next choice at clock zero rejects before the write
or position update. Selection/decoding may already have replaced the state. -/
theorem empty_clock (M : EffNTM n) (q : Fin n) (bits cert rest : BitString) (clock spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hchoices : M.choices q s = pre ++ tr :: post) (hparse : PrefixCode.parseNat cert = some (pre.length, rest))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length 0 spent
      (RetainedStart.stateFrame q.val) (word ++ s :: after))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .reject := by
  obtain ⟨a, ha, hs, ht⟩ := decode_run M q bits cert rest clock 0 spent spare word s after L pre tr post hchoices hparse hc (by omega) input hp
  let middle := (steps machine ⟨.running machine.start, input⟩ a).tape
  let r := RemoteTransition.instruction tr.write tr.move
  obtain ⟨b, hb, hu⟩ := CertificateAction.empty r (instanceCode.encode (⟨n, M⟩, bits, clock)) bits
    (rest ++ List.replicate (pre.length + 1) true) spare word.length spent
    (RetainedStart.stateFrame (encodeMachineState tr.nextState)) (word ++ s :: after) middle ht
  have h0 := Subroutine.steps_reject ClockedTapeAction.machine machine actionEmbed
    (by intro q s next hn; rw [action_transition, hn]; rfl)
    (by intro q s hn; rw [action_transition, hn]; rfl) _ b hu
  rw [config_eq hu] at h0
  have h1 := chain (config_eq hs) h0
  have hq := Nat.mul_le_mul_left ((instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5)
    (show 1 ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 5 by omega)
  exact ⟨a + b, by simp only [time, Nat.mul_one, Nat.mul_assoc] at hq ⊢; omega, congrArg Config.state h1⟩

def haltTime (size certLength : Nat) : Nat := 161 * (size + 5) * (size + 5) + certLength + 1 + HaltControl.time size certLength

/-- Classification and both halt continuations execute within this same
controller, from the replay anchor with arbitrary already-spent clock. -/
theorem halted_run (M : EffNTM n) (result : HaltState) (bits cert : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
      (RetainedStart.stateFrame (encodeMachineState (.halted (n := n) result))) (word ++ s :: after))) :
    ∃ k, k ≤ haltTime (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .halted (if result = .accept ∧ HaltedCertificate.zeros cert ≤ remaining then .accept else .reject) := by
  obtain ⟨a, ha, hs, ht⟩ := observe_run M (.halted result) bits cert clock remaining spent spare word s after L hc hl input hp
  let middle := (steps machine ⟨.running machine.start, input⟩ a).tape
  have hd := halt_step (n := n) result middle
  rw [observe_exit] at hd
  have h0 := chain (j := 1) (config_eq hs) hd
  obtain ⟨b, hb, hu⟩ := HaltControl.classified_run M result bits cert clock remaining spent spare word.length
    (word ++ s :: after) L hc hl middle ht
  -- The halt controller has two entry states, so use its transition
  -- simulation directly, including the rejecting entry.
  have h1 : steps machine ⟨.running (haltEmbed (HaltControl.entry result)), middle⟩ b =
      Subroutine.mapConfig haltEmbed MachineState.halted
        (steps HaltControl.machine ⟨.running (HaltControl.entry result), middle⟩ b) := by
    clear hb hu
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [steps_succ, ih, steps_succ]
      cases hs' : steps HaltControl.machine ⟨.running (HaltControl.entry result), middle⟩ b with
      | mk state tape =>
        cases state with
        | halted h => rfl
        | running q => exact Subroutine.step_running HaltControl.machine machine haltEmbed MachineState.halted halt_transition q tape
  rw [config_eq hu] at h1
  have h2 := chain h0 h1
  exact ⟨a + 1 + b, by unfold haltTime; omega, congrArg Config.state h2⟩

theorem short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    time size certLength ≤ 130 * (size + 5) * (size + 5) * (size + 5) := by
  have ht := CertificateLoading.short_time size certLength hc
  have hq : certLength + 1 ≤ (size + 5) * (size + 5) := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have hm := Nat.mul_le_mul_right ((size + 5) * (size + 5)) (show 385 ≤ 90 * (size + 5) by omega)
  simp only [time, decodeTime, Nat.mul_assoc] at ht hm ⊢
  omega

theorem halt_short_time (size certLength : Nat) (hc : certLength ≤ size * size + size) :
    haltTime size certLength ≤ 674 * (size + 5) * (size + 5) * (size + 5) * (size + 5) := by
  have ht := HaltControl.short_time size certLength hc
  have hq : certLength + 1 ≤ (size + 5) * (size + 5) := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have hm := Nat.mul_le_mul_left ((size + 5) * (size + 5))
    (show 1 ≤ (size + 5) * (size + 5) by exact Nat.mul_pos (by omega) (by omega))
  simp only [haltTime, Nat.mul_one, Nat.mul_assoc] at ht hm ⊢
  omega

theorem selected_step (M : EffNTM n) (q : Fin n) (before : List Symbol) (s : Symbol) (after semanticOlder : List Symbol)
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hc : M.choices q s = pre ++ tr :: post) :
    M.choiceStep ⟨.running q, IndexedTapeStep.view before s after semanticOlder⟩ pre.length =
      ⟨tr.nextState, applyMove ((IndexedTapeStep.view before s after semanticOlder).write tr.write) tr.move⟩ := by
  have hh : (M.choices q s)[pre.length]? = some tr := by
    rw [hc, List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  simp only [EffNTM.choiceStep, Tape.read, IndexedTapeStep.view, SegmentScan.fromRight, hh]

/-- The semantic continuation uses the same fixed-length padded suffix as
this physical controller; no separate certificate interpretation is assumed. -/
theorem replay_continuation (M : EffNTM n) (q : Fin n) (before : List Symbol) (s : Symbol) (after semanticOlder : List Symbol)
    (cert rest : BitString) (remaining : Nat) (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hc : M.choices q s = pre ++ tr :: post) (hp : PrefixCode.parseNat cert = some (pre.length, rest)) :
    (replayStream M ⟨.running q, IndexedTapeStep.view before s after semanticOlder⟩ (remaining + 1) 0 cert).final =
      (replayStream M ⟨tr.nextState, applyMove ((IndexedTapeStep.view before s after semanticOlder).write tr.write) tr.move⟩
        remaining 0 (rest ++ List.replicate (pre.length + 1) true)).final := by
  have hi : pre.length < (M.choices q s).length := by simp [hc]
  have hr := CertificateIndex.replay M ⟨.running q, IndexedTapeStep.view before s after semanticOlder⟩ q (remaining + 1) 0 cert rfl
  have hh : (IndexedTapeStep.view before s after semanticOlder).read = s := rfl
  have hd : CertificateIndex.load (M.choices q s).length 0 cert =
      some (pre.length, rest ++ List.replicate (pre.length + 1) true) := by simp [CertificateIndex.load, hp, hi]
  rw [hh, hd] at hr
  simpa only [selected_step M q before s after semanticOlder pre tr post hc] using hr


/-- A genuine replay prefix before the immutable initial clock supplies
all action boundary conditions. The successful physical configuration agrees
with the actual selected `EffNTM.choiceStep`, including its stored state. -/
theorem replay_prefix_run (M : EffNTM n) (bits cert rest : BitString) (clock remaining spent spare : Nat)
    (cs : ChoiceSeq) (semanticOlder later before : List Symbol) (q : Fin n)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (pre : List (Transition n)) (tr : Transition n) (post : List (Transition n))
    (hspent : cs.length = spent) (hclock : remaining + 1 + spent = clock)
    (hcap : spare + before.length = 2 * clock + 1)
    (hs : (M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs).state = .running q)
    (hleft : (M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs).tape.left = before ++ .mark :: semanticOlder)
    (hchoices : M.choices q (M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs).tape.head = pre ++ tr :: post)
    (hparse : PrefixCode.parseNat cert = some (pre.length, rest)) (input : Tape)
    (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare before.length (remaining + 1) spent
      (RetainedStart.stateFrame q.val)
      (before.reverse ++ (M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs).tape.head ::
        (M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs).tape.right))) :
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs
    ∃ k spare' before' s' after', k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      spare' + before'.length = 2 * clock + 1 ∧
      (⟨tr.nextState, IndexedTapeStep.view before' s' after' semanticOlder⟩ : Config n) = M.choiceStep c pre.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .running (done (RemoteTransition.instruction tr.write tr.move)) ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape (instanceCode.encode (⟨n, M⟩, bits, clock)) bits
          (rest ++ List.replicate (pre.length + 1) true) spare' before'.length remaining (spent + 1)
          (RetainedStart.stateFrame (encodeMachineState tr.nextState)) (before'.reverse ++ s' :: after')) := by
  let c := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs
  have hh := WindowRegister.replay_ready M bits clock semanticOlder later cs (by omega)
  have ho := headOffset_of_frame semanticOlder before c.tape hleft
  dsimp only [c] at ho
  have hbefore : before ≠ [] := by intro he; simp only [he, List.length_nil] at ho; omega
  have hf : IndexedTapeStep.Fits tr.move spare before c.tape.right := by
    cases tr.move with
    | left => exact hbefore
    | right => exact ⟨by omega, hh.2.2⟩
    | stay => trivial
  have hsize := InstanceNavigation.parsed_length (instanceCode.encode (⟨n, M⟩, bits, clock)) bits clock M
    (by simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) [])
  obtain ⟨k, spare', before', s', after', hk, hc, hv, ht, hu⟩ := running_run M q bits cert rest clock remaining spent spare
    before c.tape.head c.tape.right semanticOlder L pre tr post hchoices hparse (by omega) (by omega) hf input hp
  have hv0 : IndexedTapeStep.view before c.tape.head c.tape.right semanticOlder = c.tape := by
    cases hc' : c.tape with
    | mk left head right =>
      rw [hc'] at hleft
      simp only at hleft
      simp only [IndexedTapeStep.view, SegmentScan.fromRight, hleft]
  have he : c = ⟨.running q, IndexedTapeStep.view before c.tape.head c.tape.right semanticOlder⟩ := by
    rw [hv0]; exact config_eq hs
  have hstep := (congrArg (fun cfg => M.choiceStep cfg pre.length) he).trans
    (selected_step M q before c.tape.head c.tape.right semanticOlder pre tr post hchoices)
  refine ⟨k, spare', before', s', after', hk, by omega, ?_, ht, hu⟩
  rw [hstep, hv]

end PNP.Complexity.ReplayStep
