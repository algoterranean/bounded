import PNP.Complexity.ReplayStep

/-! A finite replay loop. The twelve completed action states restart the
represented step; only the halt controller can accept a complete replay.
The execution invariant and cost account for every restart transition. -/
namespace PNP.Complexity.ReplayLoop
open PNP.Strings PNP.TM Tape Encoding UniversalBoundedNP

set_option maxRecDepth 32768

def isDone (q : Fin 2508) : Prop :=
  1110 ≤ q.val ∧ q.val < 2418 ∧ (q.val - 1110) % 109 = 108

instance (q : Fin 2508) : Decidable (isDone q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def machine : TM 2508 where
  start := ReplayStep.machine.start
  transition := fun q s => if isDone q then
    ⟨.running ReplayStep.machine.start, s, .stay⟩
    else ReplayStep.machine.transition q s

theorem isDone_iff (q : Fin 2508) : isDone q ↔ ∃ r, q = ReplayStep.done r := by
  constructor
  · intro h
    let r : Fin 12 := ⟨(q.val - 1110) / 109, by unfold isDone at h; omega⟩
    exact ⟨r, Fin.ext (by dsimp only [ReplayStep.done, ReplayStep.actionEmbed, ClockedTapeAction.done, r]; unfold isDone at h; omega)⟩
  · rintro ⟨r, rfl⟩
    dsimp only [isDone, ReplayStep.done, ReplayStep.actionEmbed, ClockedTapeAction.done]
    omega

theorem done_transition (r : Fin 12) (s : Symbol) :
    ReplayStep.machine.transition (ReplayStep.done r) s = ⟨.halted .accept, s, .stay⟩ := by
  rw [ReplayStep.done, ReplayStep.action_transition]
  have hm : (109 * r.val + 108) % 109 = 108 := by omega
  simp only [ClockedTapeAction.machine, ClockedTapeAction.done, hm, Nat.lt_irrefl,
    ↓reduceDIte, Subroutine.mapState]

theorem running_transition (q : Fin 2508) (s : Symbol) (next : Fin 2508)
    (hn : (ReplayStep.machine.transition q s).nextState = .running next) :
    machine.transition q s = ⟨.running next, (ReplayStep.machine.transition q s).write,
      (ReplayStep.machine.transition q s).move⟩ := by
  have hd : ¬ isDone q := by
    rintro h
    obtain ⟨r, rfl⟩ := (isDone_iff q).mp h
    rw [done_transition] at hn
    cases hn
  simp only [machine, hd, ↓reduceIte, ← hn]

theorem reject_transition (q : Fin 2508) (s : Symbol)
    (hn : (ReplayStep.machine.transition q s).nextState = .halted .reject) :
    machine.transition q s = ⟨.halted .reject, (ReplayStep.machine.transition q s).write,
      (ReplayStep.machine.transition q s).move⟩ := by
  have hd : ¬ isDone q := by
    rintro h
    obtain ⟨r, rfl⟩ := (isDone_iff q).mp h
    rw [done_transition] at hn
    cases hn
  simp only [machine, hd, ↓reduceIte, ← hn]

private theorem map_id (c : Config n) : Subroutine.mapConfig id MachineState.halted c = c := by
  cases c with
  | mk state tape => cases state <;> rfl

theorem steps_running (c : Config 2508) (k : Nat) (q : Fin 2508)
    (hs : (steps ReplayStep.machine c k).state = .running q) :
    steps machine c k = steps ReplayStep.machine c k := by
  have h := Subroutine.steps_running ReplayStep.machine machine id
    (by intro q s next hn; simpa only [id_eq] using running_transition q s next hn) c k q hs
  simpa only [map_id] using h

theorem steps_reject (c : Config 2508) (k : Nat)
    (hs : (steps ReplayStep.machine c k).state = .halted .reject) :
    steps machine c k = steps ReplayStep.machine c k := by
  have h := Subroutine.steps_reject ReplayStep.machine machine id
    (by intro q s next hn; simpa only [id_eq] using running_transition q s next hn)
    (by intro q s hn; simpa only [id_eq] using reject_transition q s hn) c k hs
  simpa only [map_id] using h

theorem restart (r : Fin 12) (tape : Tape) :
    step machine ⟨.running (ReplayStep.done r), tape⟩ = ⟨.running machine.start, tape⟩ := by
  have hd := (isDone_iff (ReplayStep.done r)).mpr ⟨r, rfl⟩
  simp only [step, machine, hd, ↓reduceIte, Tape.read, Tape.write, applyMove]

theorem halt_transition (q : Fin 90) (s : Symbol) :
    machine.transition (ReplayStep.haltEmbed q) s =
      ⟨Subroutine.mapState ReplayStep.haltEmbed MachineState.halted (HaltControl.machine.transition q s).nextState,
        (HaltControl.machine.transition q s).write, (HaltControl.machine.transition q s).move⟩ := by
  have hd : ¬ isDone (ReplayStep.haltEmbed q) := by simp only [isDone, ReplayStep.haltEmbed]; omega
  simp only [machine, hd, ↓reduceIte, ReplayStep.halt_transition]

private theorem config_eq {c : Config n} {s : MachineState n} (h : c.state = s) : c = ⟨s, c.tape⟩ := by rw [← h]

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by rw [steps_add, h, g]

/-- Genuine terminal acceptance is simulated through the halt block, whose
states are disjoint from the intercepted completed-action exits. -/
theorem halted_run (M : EffNTM n) (result : HaltState) (bits cert : BitString) (clock remaining spent spare : Nat)
    (word : List Symbol) (s : Symbol) (after : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (hc : spare + word.length ≤ 2 * (instanceCode.encode (⟨n, M⟩, bits, clock)).length + 1)
    (hl : remaining + spent + bits.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length)
    (input : Tape) (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare word.length remaining spent
      (RetainedStart.stateFrame (encodeMachineState (.halted (n := n) result))) (word ++ s :: after))) :
    ∃ k, k ≤ ReplayStep.haltTime (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .halted (if result = .accept ∧ HaltedCertificate.zeros cert ≤ remaining then .accept else .reject) := by
  obtain ⟨a, ha, hs, ht⟩ := ReplayStep.observe_run M (.halted result) bits cert clock remaining spent spare word s after L hc hl input hp
  have he := steps_running _ a _ hs
  let middle := (steps ReplayStep.machine ⟨.running ReplayStep.machine.start, input⟩ a).tape
  have hd := ReplayStep.halt_step (n := n) result middle
  rw [ReplayStep.observe_exit] at hd
  have hd' := steps_running _ 1 _ (congrArg Config.state hd)
  have h0 := chain (he.trans (config_eq hs)) (hd'.trans hd)
  obtain ⟨b, hb, hu⟩ := HaltControl.classified_run M result bits cert clock remaining spent spare word.length
    (word ++ s :: after) L hc hl middle ht
  have h1 : steps machine ⟨.running (ReplayStep.haltEmbed (HaltControl.entry result)), middle⟩ b =
      Subroutine.mapConfig ReplayStep.haltEmbed MachineState.halted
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
        | running q => exact Subroutine.step_running HaltControl.machine machine ReplayStep.haltEmbed MachineState.halted halt_transition q tape
  rw [config_eq hu] at h1
  have h2 := chain h0 h1
  exact ⟨a + 1 + b, by unfold ReplayStep.haltTime; omega, congrArg Config.state h2⟩

/-- The physical anchor represents a genuine semantic prefix. The immutable
initial clock is partitioned between remaining fuel and the enlarged gap. -/
def Represents (M : EffNTM n) (bits : BitString) (clock : Nat)
    (semanticOlder later : List Symbol) (cs : ChoiceSeq) (remaining : Nat)
    (cert : BitString) (input : Tape) : Prop :=
  let c := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs
  ∃ spare before, remaining + cs.length = clock ∧ spare + before.length = 2 * clock + 1 ∧
    c.tape.left = before ++ .mark :: semanticOlder ∧
    TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare before.length remaining cs.length
      (RetainedStart.stateFrame (encodeMachineState c.state)) (before.reverse ++ c.tape.head :: c.tape.right))

def time (size certLength remaining : Nat) : Nat :=
  (remaining + 1) * (ReplayStep.time size certLength + 1) + ReplayStep.haltTime size certLength

theorem time_terminal (size certLength remaining : Nat) :
    ReplayStep.time size certLength ≤ time size certLength remaining ∧
      ReplayStep.haltTime size certLength ≤ time size certLength remaining := by
  have h := Nat.mul_le_mul_right (ReplayStep.time size certLength + 1) (show 1 ≤ remaining + 1 by omega)
  simp only [time, Nat.one_mul] at h ⊢
  omega

theorem time_step (size certLength remaining : Nat) :
    ReplayStep.time size certLength + 1 + time size certLength remaining = time size certLength (remaining + 1) := by
  simp only [time, Nat.add_mul, Nat.one_mul]
  omega

/-- A complete run of the fixed finite controller, from any represented
prefix, halts with exactly the streaming verifier's acceptance result.
No transition-fit or per-iteration correctness assumptions are supplied. -/
theorem run (M : EffNTM n) (bits : BitString) (clock : Nat)
    (semanticOlder later : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (remaining : Nat) (cert : BitString) (cs : ChoiceSeq) (input : Tape)
    (hp : Represents M bits clock semanticOlder later cs remaining cert input) :
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length remaining ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .halted (if (replayStream M c remaining 0 cert).accepts then .accept else .reject) := by
  induction remaining using Nat.strongRecOn generalizing cert cs input with
  | ind remaining ih =>
    obtain ⟨spare, before, hclock, hcap, hleft, hp⟩ := hp
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs
    let size := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
    change TapeEquiv input (CertificateNavigation.runtimeRegisterTape
      (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare before.length remaining cs.length
      (RetainedStart.stateFrame (encodeMachineState c.state)) (before.reverse ++ c.tape.head :: c.tape.right)) at hp
    have hsize := InstanceNavigation.parsed_length (instanceCode.encode (⟨n, M⟩, bits, clock)) bits clock M
      (by simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) [])
    have hc : spare + before.reverse.length ≤ 2 * size + 1 := by simp only [List.length_reverse]; dsimp only [size]; omega
    have hl : remaining + cs.length + bits.length ≤ size := by dsimp only [size]; omega
    have hb := time_terminal size cert.length remaining
    change ∃ k, k ≤ time size cert.length remaining ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .halted (if (replayStream M c remaining 0 cert).accepts then .accept else .reject)
    cases hs : c.state with
    | halted result =>
      obtain ⟨k, hk, ht⟩ := halted_run M result bits cert clock remaining cs.length spare before.reverse c.tape.head c.tape.right L hc hl input
        (by simpa only [List.length_reverse, ← hs] using hp)
      refine ⟨k, Nat.le_trans hk hb.2, ?_⟩
      cases result with
      | accept => simpa only [HaltedCertificate.accepting M c remaining 0 cert hs, decide_eq_true_eq, true_and] using ht
      | reject => simpa only [HaltedCertificate.rejecting M c remaining 0 cert hs, Bool.false_eq_true,
          HaltState.noConfusion, false_and, ↓reduceIte] using ht
    | running q =>
      have hp' : TapeEquiv input (CertificateNavigation.runtimeRegisterTape
          (instanceCode.encode (⟨n, M⟩, bits, clock)) bits cert spare before.reverse.length remaining cs.length
          (RetainedStart.stateFrame q.val) (before.reverse ++ c.tape.head :: c.tape.right)) := by
        simpa only [List.length_reverse, hs, encodeMachineState] using hp
      have hr := CertificateIndex.replay M c q remaining 0 cert hs
      cases hd : CertificateIndex.load (M.choices q c.tape.head).length 0 cert with
      | none =>
        obtain ⟨k, hk, ht⟩ := ReplayStep.invalid_choice M q bits cert clock remaining cs.length spare before.reverse c.tape.head c.tape.right L hd hc hl input hp'
        have he := steps_reject _ k ht
        rw [show c.tape.read = c.tape.head from rfl, hd] at hr
        refine ⟨k, Nat.le_trans hk hb.1, ?_⟩
        simpa only [hr, Bool.false_eq_true, ↓reduceIte] using (congrArg Config.state he).trans ht
      | some pair =>
        obtain ⟨index, padded⟩ := pair
        obtain ⟨pre, tr, post, tail, hchoices, hindex, hparse, hpad⟩ := CertificateIndex.selected (M.choices q c.tape.head) cert index padded hd
        have hlen := (CertificateIndex.loaded _ 0 cert index padded hd).2
        rw [show c.tape.read = c.tape.head from rfl, hd] at hr
        cases remaining with
        | zero =>
          obtain ⟨k, hk, ht⟩ := ReplayStep.empty_clock M q bits cert tail clock cs.length spare before.reverse c.tape.head c.tape.right L pre tr post hchoices hparse hc (by simpa only [Nat.zero_add] using hl) input hp'
          have he := steps_reject _ k ht
          refine ⟨k, Nat.le_trans hk hb.1, ?_⟩
          simpa only [ReplayResult.accepts, hr, Bool.false_eq_true, ↓reduceIte] using (congrArg Config.state he).trans ht
        | succ remaining =>
          obtain ⟨a, spare', before', s', after', ha, hcap', hsem, hs', ht⟩ := ReplayStep.replay_prefix_run M bits cert tail clock remaining cs.length spare
            cs semanticOlder later before q L pre tr post rfl hclock hcap hs hleft hchoices hparse input
            (by simpa only [List.length_reverse] using hp')
          let c' := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ (cs ++ [index])
          have hnext : (⟨tr.nextState, IndexedTapeStep.view before' s' after' semanticOlder⟩ : Config n) = c' := by
            simpa only [c', EffNTM.runChoices_append, EffNTM.runChoices_cons, EffNTM.runChoices_nil, hindex] using hsem
          have he := steps_running _ a _ hs'
          have hrestart := chain (j := 1) (he.trans (config_eq hs')) (restart _ _)
          let middle := (steps ReplayStep.machine ⟨.running ReplayStep.machine.start, input⟩ a).tape
          have hinv : Represents M bits clock semanticOlder later (cs ++ [index]) remaining padded middle := by
            refine ⟨spare', before', by simp only [List.length_append, List.length_cons, List.length_nil]; omega, hcap', ?_, ?_⟩
            · change c'.tape.left = _
              rw [← hnext]
              rfl
            · change TapeEquiv middle (CertificateNavigation.runtimeRegisterTape _ bits padded spare' before'.length remaining
                (cs ++ [index]).length (RetainedStart.stateFrame (encodeMachineState c'.state))
                (before'.reverse ++ c'.tape.head :: c'.tape.right))
              rw [← hnext, hpad]
              simpa only [List.length_append, List.length_cons, List.length_nil] using ht
          obtain ⟨b, hb', hu⟩ := ih remaining (by omega) padded (cs ++ [index]) middle hinv
          have htotal := chain hrestart (config_eq hu)
          have haccept : (replayStream M c (remaining + 1) 0 cert).accepts =
              (replayStream M c' remaining 0 padded).accepts := by
            unfold ReplayResult.accepts
            simpa only [c', EffNTM.runChoices_append, EffNTM.runChoices_cons, EffNTM.runChoices_nil] using
              congrArg (fun final : Option (Config n) => match final with | some cfg => cfg.state.isAccept | none => false) hr
          refine ⟨a + 1 + b, ?_, ?_⟩
          · rw [hlen] at hb'
            rw [← time_step]
            dsimp only [size]
            omega
          · simpa only [haccept] using congrArg Config.state htotal

/-- The initialized tape establishes the invariant with an empty semantic
prefix. Physical exterior workspace does not enter the simulated tape. -/
theorem initial_represents (M : EffNTM n) (bits cert : BitString) (clock : Nat) (input : Tape)
    (hp : TapeEquiv input (RegisteredWindow.outputTape bits clock
      (InstanceSyntax.descriptionFrame (instanceCode.encode (⟨n, M⟩, bits, clock))
        (CertificateInit.sourceFrame (instanceCode.encode (⟨n, M⟩, bits, clock)) cert M.start.val)))) :
    Represents M bits clock [] [] [] clock cert input := by
  refine ⟨clock, List.replicate (clock + 1) .blank, by simp, by simp; omega, ?_, ?_⟩
  · cases bits <;> rfl
  · rw [CertificateNavigation.initial_tape] at hp
    cases bits <;> simpa only [EffNTM.runChoices_nil, TapeWindow.tape, SegmentScan.fromRight,
      List.map_nil, List.map_cons, List.nil_append, List.length_replicate,
      List.reverse_replicate, CertificateNavigation.runtime_zero, encodeMachineState,
      RegisteredWindow.windowData, List.append_assoc] using hp

theorem initialized_run (M : EffNTM n) (bits cert : BitString) (clock : Nat) (input : Tape)
    (hp : TapeEquiv input (RegisteredWindow.outputTape bits clock
      (InstanceSyntax.descriptionFrame (instanceCode.encode (⟨n, M⟩, bits, clock))
        (CertificateInit.sourceFrame (instanceCode.encode (⟨n, M⟩, bits, clock)) cert M.start.val)))) :
    ∃ k, k ≤ time (instanceCode.encode (⟨n, M⟩, bits, clock)).length cert.length clock ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .halted (if verifyStream M bits clock cert then .accept else .reject) := by
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout (instanceCode.encode (⟨n, M⟩, bits, clock)) bits clock M
    (by simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) [])
  simpa only [EffNTM.runChoices_nil, window_verifyStream] using
    run M bits clock [] [] L clock cert [] input (initial_represents M bits cert clock input hp)

theorem short_time (size certLength remaining : Nat) (hc : certLength ≤ size * size + size) (hr : remaining ≤ size) :
    time size certLength remaining ≤ 805 * (size + 5) * (size + 5) * (size + 5) * (size + 5) := by
  have hs := ReplayStep.short_time size certLength hc
  have ht := ReplayStep.halt_short_time size certLength hc
  have hpos : 1 ≤ (size + 5) * (size + 5) * (size + 5) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hm := Nat.mul_le_mul (show remaining + 1 ≤ size + 5 by omega)
    (show ReplayStep.time size certLength + 1 ≤ 131 * (size + 5) * (size + 5) * (size + 5) by
      simp only [Nat.mul_assoc] at hs hpos ⊢; omega)
  simp only [time, Nat.mul_assoc, Nat.mul_left_comm (size + 5) 131] at hm ht ⊢
  omega

/-- The polynomial bound controls every intermediate physical tape, even
while a subroutine is using scratch. Arbitrary equivalent input padding is
charged to the actual starting span rather than silently discarded. -/
theorem short_run (M : EffNTM n) (bits : BitString) (clock : Nat)
    (semanticOlder later : List Symbol)
    (L : InstanceNavigation.Layout (instanceCode.encode (⟨n, M⟩, bits, clock)))
    (remaining : Nat) (cert : BitString) (cs : ChoiceSeq) (input : Tape)
    (hp : Represents M bits clock semanticOlder later cs remaining cert input)
    (hc : cert.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length *
      (instanceCode.encode (⟨n, M⟩, bits, clock)).length + (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape bits clock semanticOlder later⟩ cs
    let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
    ∃ k, k ≤ 805 * (N + 5) * (N + 5) * (N + 5) * (N + 5) ∧
      (steps machine ⟨.running machine.start, input⟩ k).state =
        .halted (if (replayStream M c remaining 0 cert).accepts then .accept else .reject) ∧
      ∀ j, j ≤ k → tapeSpan (steps machine ⟨.running machine.start, input⟩ j).tape ≤
        tapeSpan input + 805 * (N + 5) * (N + 5) * (N + 5) * (N + 5) := by
  obtain ⟨k, hk, ht⟩ := run M bits clock semanticOlder later L remaining cert cs input hp
  have hclock : remaining ≤ clock := by obtain ⟨_, _, h, _⟩ := hp; omega
  have hsize := InstanceNavigation.parsed_length (instanceCode.encode (⟨n, M⟩, bits, clock)) bits clock M
    (by simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) [])
  have hb := short_time _ cert.length remaining hc (by omega)
  refine ⟨k, Nat.le_trans hk hb, ht, ?_⟩
  intro j hj
  have hs := steps_span machine ⟨.running machine.start, input⟩ j
  dsimp only at hs
  omega

/-- Canonical initialized tape, with no arbitrary exterior blank padding. -/
def preparedTape (M : EffNTM n) (bits cert : BitString) (clock : Nat) : Tape :=
  RegisteredWindow.outputTape bits clock
    (InstanceSyntax.descriptionFrame (instanceCode.encode (⟨n, M⟩, bits, clock))
      (CertificateInit.sourceFrame (instanceCode.encode (⟨n, M⟩, bits, clock)) cert M.start.val))

theorem prepared_span (M : EffNTM n) (bits cert : BitString) (clock : Nat) :
    let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
    tapeSpan (preparedTape M bits cert clock) ≤ 65 * (N + 5) * (N + 5) + cert.length := by
  have hp : instanceCode.parse (instanceCode.encode (⟨n, M⟩, bits, clock)) = some ((⟨n, M⟩, bits, clock), []) :=
    by simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) []
  have ht := CertificateInit.parsed_span _ bits cert clock M hp
  simpa only [CertificateInit.resultTape, InstanceStart.parsed_start _ bits clock M hp,
    InstanceRegister.result_success _ bits clock ⟨n, M⟩ _ hp] using ht

/-- Both the halting time and the maximum explicit tape span are polynomial
from the canonical initialized representation, including all scratch phases. -/
theorem prepared_short_run (M : EffNTM n) (bits cert : BitString) (clock : Nat)
    (hc : cert.length ≤ (instanceCode.encode (⟨n, M⟩, bits, clock)).length *
      (instanceCode.encode (⟨n, M⟩, bits, clock)).length + (instanceCode.encode (⟨n, M⟩, bits, clock)).length) :
    let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
    ∃ k, k ≤ 805 * (N + 5) * (N + 5) * (N + 5) * (N + 5) ∧
      (steps machine ⟨.running machine.start, preparedTape M bits cert clock⟩ k).state =
        .halted (if verifyStream M bits clock cert then .accept else .reject) ∧
      ∀ j, j ≤ k → tapeSpan (steps machine ⟨.running machine.start, preparedTape M bits cert clock⟩ j).tape ≤
        871 * (N + 5) * (N + 5) * (N + 5) * (N + 5) := by
  let N := (instanceCode.encode (⟨n, M⟩, bits, clock)).length
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout (instanceCode.encode (⟨n, M⟩, bits, clock)) bits clock M
    (by simpa only [List.append_nil] using instanceCode.roundtrip (⟨n, M⟩, bits, clock) [])
  obtain ⟨k, hk, ht, hspace⟩ := short_run M bits clock [] [] L clock cert [] (preparedTape M bits cert clock)
    (initial_represents M bits cert clock _ (TapeEquiv.refl _)) hc
  refine ⟨k, hk, by simpa only [EffNTM.runChoices_nil, window_verifyStream] using ht, ?_⟩
  intro j hj
  have hs := prepared_span M bits cert clock
  have hcert : cert.length ≤ (N + 5) * (N + 5) := by
    dsimp only [N]; simp only [Nat.mul_add, Nat.add_mul]; omega
  have hq := Nat.mul_le_mul_left ((N + 5) * (N + 5))
    (show 1 ≤ (N + 5) * (N + 5) by exact Nat.mul_pos (by omega) (by omega))
  have hh := hspace j hj
  change tapeSpan (preparedTape M bits cert clock) ≤ 65 * (N + 5) * (N + 5) + cert.length at hs
  change tapeSpan (steps machine ⟨.running machine.start, preparedTape M bits cert clock⟩ j).tape ≤
    tapeSpan (preparedTape M bits cert clock) + 805 * (N + 5) * (N + 5) * (N + 5) * (N + 5) at hh
  change tapeSpan (steps machine ⟨.running machine.start, preparedTape M bits cert clock⟩ j).tape ≤
    871 * (N + 5) * (N + 5) * (N + 5) * (N + 5)
  simp only [Nat.mul_assoc, Nat.mul_one] at hs hh hq ⊢
  omega

end PNP.Complexity.ReplayLoop
