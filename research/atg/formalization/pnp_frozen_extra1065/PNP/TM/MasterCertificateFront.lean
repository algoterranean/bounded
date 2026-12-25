import PNP.TM.CertificateQueue
import PNP.TM.TapeEquivStep

/-! Fetch one relevant certificate bit from a binary master cursor, consume
it in place, and restore that exact cursor. A temporary blank bookmarks the
master cell. Its original bit is carried in finite control throughout the
certificate operation and return; the exterior register is preserved. -/

namespace PNP.TM.MasterCertificateFront

open PNP.Strings PNP.Complexity SegmentScan

def flag (b : Bool) : Nat := if b then 1 else 0
def code : Option Bool → Nat
  | some false => 0 | some true => 1 | none => 2
def decode (i : Nat) : Option Bool := if i = 0 then some false else if i = 1 then some true else none

theorem flag_lt (b : Bool) : flag b < 2 := by cases b <;> decide
theorem code_lt (r : Option Bool) : code r < 3 := by cases r with
  | none => decide
  | some b => cases b <;> decide
theorem decode_code (r : Option Bool) : decode (code r) = r := by cases r with
  | none => rfl
  | some b => cases b <;> rfl

def cursor (before source cert : BitString) (state later : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark :: state)
    (source.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))

def frame (before after : BitString) (state : List Symbol) : List Symbol :=
  (after.map bitToSymbol).reverse ++ .blank :: ((before.map bitToSymbol).reverse ++ .mark :: state)

def entered (b : Bool) : Fin 5 := ⟨3 + flag b, by have := flag_lt b; omega⟩

def enter : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 1, .mark => ⟨.running (entered false), .mark, .right⟩
    | 2, .mark => ⟨.running (entered true), .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def back (b : Bool) : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .blank => ⟨.halted .accept, bitToSymbol b, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem enter_run (before after cert : BitString) (b : Bool) (state later : List Symbol) :
    steps enter ⟨.running enter.start, cursor before (b :: after) cert state later⟩ (after.length + 2) =
      ⟨.running (entered b), CertificateQueue.tape cert (frame before after state) later⟩ := by
  let q : Fin 5 := ⟨1 + flag b, by have := flag_lt b; omega⟩
  let older := (before.map bitToSymbol).reverse ++ .mark :: state
  let rest := .mark :: (cert.map bitToSymbol ++ .mark :: later)
  have h0 := step_right enter 0 (bitToSymbol b) .blank (.running q) older
    (after.map bitToSymbol ++ rest) (by cases b <;> rfl)
  have h1 := scan_right enter q id (after.map bitToSymbol) (.blank :: older) rest (by
    intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; cases b <;> cases a <;> rfl)
  simp only [List.map_id, List.length_map] at h1
  have h2 := step_right enter q .mark .mark (.running (entered b)) (frame before after state)
    (cert.map bitToSymbol ++ .mark :: later) (by cases b <;> rfl)
  simpa only [show 1 + after.length + 1 = after.length + 2 by omega] using chain (chain (i := 1) h0 h1) (j := 1) h2

theorem back_run (before after cert : BitString) (b : Bool) (state later : List Symbol) :
    steps (back b) ⟨.running (back b).start, CertificateQueue.tape cert (frame before after state) later⟩
      (after.length + 3) = ⟨.halted .accept, cursor before (b :: after) cert state later⟩ := by
  have h0 : step (back b) ⟨.running (back b).start, CertificateQueue.tape cert (frame before after state) later⟩ =
      ⟨.running 1, fromRight (frame before after state) (.mark :: (cert.map bitToSymbol ++ .mark :: later))⟩ := by
    cases cert <;> rfl
  have h1 := step_left (back b) 1 .mark .mark (.running 2) (frame before after state)
    (cert.map bitToSymbol ++ .mark :: later) rfl
  have h2 := scan_left (back b) 2 id (after.map bitToSymbol).reverse
    (.blank :: ((before.map bitToSymbol).reverse ++ .mark :: state))
    (.mark :: (cert.map bitToSymbol ++ .mark :: later)) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases a <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h2
  have h3 : steps (back b) ⟨.running 2,
      fromRight ((before.map bitToSymbol).reverse ++ .mark :: state)
        (.blank :: (after.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)))⟩ 1 =
      ⟨.halted .accept, cursor before (b :: after) cert state later⟩ := by cases b <;> rfl
  simpa only [show 1 + 1 + after.length + 1 = after.length + 3 by omega] using
    chain (chain (chain (i := 1) h0 (j := 1) h1) h2) h3

def enterEmbed (q : Fin 5) : Fin 52 := ⟨q.val, by omega⟩
def frontEmbed (b : Bool) (q : Fin 13) : Fin 52 := ⟨5 + 13 * flag b + q.val, by have := flag_lt b; omega⟩
def backEmbed (b : Bool) (r : Option Bool) (q : Fin 3) : Fin 52 :=
  ⟨31 + 9 * flag b + 3 * code r + q.val, by have := flag_lt b; have := code_lt r; omega⟩
def done (r : Option Bool) : Fin 52 := ⟨49 + code r, by have := code_lt r; omega⟩
def backResume (r : Option Bool) : HaltState → MachineState 52
  | .accept => .running (done r) | .reject => .halted .reject

def machine : TM 52 where
  start := enterEmbed enter.start
  transition := fun q s =>
    if h : q.val < 5 then
      if q.val < 3 then
        let tr := enter.transition ⟨q.val, h⟩ s
        ⟨Subroutine.mapState enterEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
      else ⟨.running (frontEmbed (decide (q.val = 4)) CertificateQueue.machine.start), s, .stay⟩
    else if h' : q.val < 31 then
      let saved := decide ((q.val - 5) / 13 = 1)
      let p := (q.val - 5) % 13
      if p < 10 then
        let tr := CertificateQueue.machine.transition ⟨p, by omega⟩ s
        ⟨Subroutine.mapState (frontEmbed saved) MachineState.halted tr.nextState, tr.write, tr.move⟩
      else ⟨.running (backEmbed saved (decode (p - 10)) (back saved).start), s, .stay⟩
    else if h'' : q.val < 49 then
      let saved := decide ((q.val - 31) / 9 = 1)
      let result := decode (((q.val - 31) % 9) / 3)
      let tr := (back saved).transition ⟨(q.val - 31) % 3, by omega⟩ s
      ⟨Subroutine.mapState (backEmbed saved result) (backResume result) tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

theorem enter_transition (q : Fin 5) (s : Symbol) (next : Fin 5)
    (hn : (enter.transition q s).nextState = .running next) :
    machine.transition (enterEmbed q) s =
      ⟨.running (enterEmbed next), (enter.transition q s).write, (enter.transition q s).move⟩ := by
  have hq : q.val < 3 := by
    by_cases h : q.val < 3
    · exact h
    have he : q.val = 3 ∨ q.val = 4 := by omega
    rcases he with he | he <;> simp [enter, he] at hn
  simp [machine, enterEmbed, q.isLt, hq, hn, Subroutine.mapState]

theorem front_transition (b : Bool) (q : Fin 13) (s : Symbol) (next : Fin 13)
    (hn : (CertificateQueue.machine.transition q s).nextState = .running next) :
    machine.transition (frontEmbed b q) s =
      ⟨.running (frontEmbed b next), (CertificateQueue.machine.transition q s).write,
        (CertificateQueue.machine.transition q s).move⟩ := by
  have hq : q.val < 10 := by
    by_cases h : q.val < 10
    · exact h
    have he : q.val = 10 ∨ q.val = 11 ∨ q.val = 12 := by omega
    rcases he with he | he | he <;> simp [CertificateQueue.machine, he] at hn
  have hf := flag_lt b
  have hm : (13 * flag b + q.val) % 13 = q.val := by omega
  have hd : (13 * flag b + q.val) / 13 = flag b := by omega
  have hb : decide (flag b = 1) = b := by cases b <;> rfl
  simp only [machine, frontEmbed, show ¬ 5 + 13 * flag b + q.val < 5 by omega,
    show 5 + 13 * flag b + q.val < 31 by omega, ↓reduceDIte,
    show 5 + 13 * flag b + q.val - 5 = 13 * flag b + q.val by omega,
    hm, hd, hb, hq, ↓reduceIte, Fin.eta, hn, Subroutine.mapState]

theorem back_transition (b : Bool) (r : Option Bool) (q : Fin 3) (s : Symbol) :
    machine.transition (backEmbed b r q) s =
      ⟨Subroutine.mapState (backEmbed b r) (backResume r) ((back b).transition q s).nextState,
        ((back b).transition q s).write, ((back b).transition q s).move⟩ := by
  have hf := flag_lt b
  have hr := code_lt r
  have h9 : (9 * flag b + 3 * code r + q.val) % 9 = 3 * code r + q.val := by omega
  have hd : (9 * flag b + 3 * code r + q.val) / 9 = flag b := by omega
  have h3 : (9 * flag b + 3 * code r + q.val) % 3 = q.val := by omega
  have hc : (3 * code r + q.val) / 3 = code r := by omega
  have hb : decide (flag b = 1) = b := by cases b <;> rfl
  simp only [machine, backEmbed, show ¬ 31 + 9 * flag b + 3 * code r + q.val < 5 by omega,
    show ¬ 31 + 9 * flag b + 3 * code r + q.val < 31 by omega,
    show 31 + 9 * flag b + 3 * code r + q.val < 49 by omega, ↓reduceDIte,
    show 31 + 9 * flag b + 3 * code r + q.val - 31 = 9 * flag b + 3 * code r + q.val by omega,
    h9, hd, h3, hc, hb, decode_code, Fin.eta]

theorem enter_step (b : Bool) (tape : Tape) :
    step machine ⟨.running (enterEmbed (entered b)), tape⟩ =
      ⟨.running (frontEmbed b CertificateQueue.machine.start), tape⟩ := by
  cases b <;> cases tape <;> rfl

theorem front_step (b : Bool) (r : Option Bool) (tape : Tape) :
    step machine ⟨.running (frontEmbed b (CertificateQueue.done r)), tape⟩ =
      ⟨.running (backEmbed b r (back b).start), tape⟩ := by
  cases r with
  | none => cases b <;> cases tape <;> rfl
  | some a => cases a <;> cases b <;> cases tape <;> rfl

theorem run (before after cert : BitString) (b : Bool) (state later : List Symbol) :
    ∃ k, k ≤ 2 * after.length + 4 * cert.length + 12 ∧
      steps machine ⟨.running machine.start, cursor before (b :: after) cert state later⟩ k =
        ⟨.running (done (CertificateStream.front cert)),
          cursor before (b :: after) (CertificateStream.advance cert) state later⟩ := by
  have h0 := enter_run before after cert b state later
  have h1 := Subroutine.steps_running enter machine enterEmbed enter_transition _ (after.length + 2)
    (entered b) (congrArg Config.state h0)
  rw [h0] at h1
  obtain ⟨a, ha, h2⟩ := CertificateQueue.run cert (frame before after state) later
  have h3 := Subroutine.steps_running CertificateQueue.machine machine (frontEmbed b) (front_transition b) _ a
    (CertificateQueue.done (CertificateStream.front cert)) (congrArg Config.state h2)
  rw [h2] at h3
  have h4 := back_run before after (CertificateStream.advance cert) b state later
  obtain ⟨j, hj, h5⟩ := Subroutine.bounded_run (back b) machine (backEmbed b (CertificateStream.front cert))
    (backResume (CertificateStream.front cert)) (back_transition b (CertificateStream.front cert)) _ _ _ .accept h4
  refine ⟨after.length + 2 + 1 + a + 1 + j, by omega, ?_⟩
  exact chain (chain (chain (chain h1 (j := 1) (enter_step b _)) h3) (j := 1) (front_step b _ _)) h5

theorem run_equiv (before after cert : BitString) (b : Bool) (state later : List Symbol) (input : Tape)
    (hp : Tape.TapeEquiv input (cursor before (b :: after) cert state later)) :
    ∃ k, k ≤ 2 * after.length + 4 * cert.length + 12 ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .running (done (CertificateStream.front cert)) ∧
      Tape.TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (cursor before (b :: after) (CertificateStream.advance cert) state later) := by
  obtain ⟨k, hk, ht⟩ := run before after cert b state later
  have he := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

end PNP.TM.MasterCertificateFront
