import PNP.TM.ProductCounter
import PNP.TM.Subroutine

/-! Spend a counter credit from a certificate cursor. A temporary blank
bookmarks the current bit, which is restored on success. Both binary fields
and all counter widths retain their positions. -/
namespace PNP.TM.CertificateCredit
open PNP.Strings SegmentScan

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def cursor (input before : BitString) (ou remaining iu inner : Nat) (older right : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark :: ((input.map bitToSymbol).reverse ++ .mark ::
    ProductCounter.frame ou remaining iu inner older)) right

def tail (input before : BitString) (later : List Symbol) : List Symbol :=
  input.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ .blank :: later)

def certSeek (b : Bool) : Fin 7 := if b then 1 else 2
def inputSeek (b : Bool) : Fin 7 := if b then 3 else 4
def done (b : Bool) : Fin 7 := if b then 5 else 6

def seek : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .blank, .left⟩
    | 0, .zero => ⟨.running 2, .blank, .left⟩
    | 1, .one | 1, .zero => ⟨.running 1, s, .left⟩
    | 2, .one | 2, .zero => ⟨.running 2, s, .left⟩
    | 1, .mark => ⟨.running 3, s, .left⟩
    | 2, .mark => ⟨.running 4, s, .left⟩
    | 3, .one | 3, .zero => ⟨.running 3, s, .left⟩
    | 4, .one | 4, .zero => ⟨.running 4, s, .left⟩
    | 3, .mark => ⟨.running 5, s, .stay⟩
    | 4, .mark => ⟨.running 6, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def home (b : Bool) : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .right⟩
    | 1, .one | 1, .zero => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 2, s, .right⟩
    | 2, .one | 2, .zero => ⟨.running 2, s, .right⟩
    | 2, .blank => ⟨.halted .accept, bitToSymbol b, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def body (b : Bool) : TM 10 := seq ProductCounter.machine (home b)
def seekEmbed (q : Fin 7) : Fin 27 := ⟨q.val, by omega⟩
def bodyEmbed (b : Bool) (q : Fin 10) : Fin 27 := ⟨(if b then 7 else 17) + q.val, by cases b <;> simp <;> omega⟩

def machine : TM 27 where
  start := 0
  transition := fun q s =>
    if h : q.val < 5 then
      let tr := seek.transition ⟨q.val, by omega⟩ s
      ⟨Subroutine.mapState seekEmbed MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if q.val < 7 then
      ⟨.running (bodyEmbed (q.val = 5) (body (q.val = 5)).start), s, .stay⟩
    else if h' : q.val < 17 then
      let tr := (body true).transition ⟨q.val - 7, by omega⟩ s
      ⟨Subroutine.mapState (bodyEmbed true) MachineState.halted tr.nextState, tr.write, tr.move⟩
    else
      let tr := (body false).transition ⟨q.val - 17, by omega⟩ s
      ⟨Subroutine.mapState (bodyEmbed false) MachineState.halted tr.nextState, tr.write, tr.move⟩

theorem seek_run (b : Bool) (input before : BitString) (ou remaining iu inner : Nat) (older later : List Symbol) :
    steps seek ⟨.running 0, cursor input before ou remaining iu inner older (bitToSymbol b :: later)⟩
      (input.length + before.length + 3) =
      ⟨.running (done b), ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ := by
  let F := ProductCounter.frame ou remaining iu inner older
  have h0 := step_left seek 0 (bitToSymbol b) .blank (.running (certSeek b))
    ((before.map bitToSymbol).reverse ++ .mark :: ((input.map bitToSymbol).reverse ++ .mark :: F)) later (by cases b <;> rfl)
  have h1 := scan_left seek (certSeek b) id (before.map bitToSymbol).reverse
    (.mark :: ((input.map bitToSymbol).reverse ++ .mark :: F)) (.blank :: later) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> cases a <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_fromLeft seek (certSeek b) .mark .mark (.running (inputSeek b))
    ((input.map bitToSymbol).reverse ++ .mark :: F) (before.map bitToSymbol ++ .blank :: later) (by cases b <;> rfl)
  have h3 := scan_left seek (inputSeek b) id (input.map bitToSymbol).reverse (.mark :: F)
    (.mark :: (before.map bitToSymbol ++ .blank :: later)) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> cases a <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h3
  have h4 : steps seek ⟨.running (inputSeek b), ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ 1 =
      ⟨.running (done b), ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ := by cases b <;> rfl
  simpa only [show 1 + before.length + 1 + input.length + 1 = input.length + before.length + 3 by omega] using
    chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4

theorem home_run (b : Bool) (input before : BitString) (ou remaining iu inner : Nat) (older later : List Symbol) :
    steps (home b) ⟨.running 0, ProductCounter.layout ou remaining iu inner older (tail input before later)⟩
      (input.length + before.length + 3) =
      ⟨.halted .accept, cursor input before ou remaining iu inner older (bitToSymbol b :: later)⟩ := by
  let F := ProductCounter.frame ou remaining iu inner older
  have h0 := step_right (home b) 0 .mark .mark (.running 1) F (tail input before later) rfl
  have h1 := scan_right (home b) 1 id (input.map bitToSymbol) (.mark :: F)
    (.mark :: (before.map bitToSymbol ++ .blank :: later)) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; cases a <;> rfl)
  simp only [List.map_id, List.length_map] at h1
  have h2 := step_right (home b) 1 .mark .mark (.running 2)
    ((input.map bitToSymbol).reverse ++ .mark :: F) (before.map bitToSymbol ++ .blank :: later) rfl
  have h3 := scan_right (home b) 2 id (before.map bitToSymbol)
    (.mark :: ((input.map bitToSymbol).reverse ++ .mark :: F)) (.blank :: later) (by
      intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; cases a <;> rfl)
  simp only [List.map_id, List.length_map] at h3
  have h4 : steps (home b) ⟨.running 2, cursor input before ou remaining iu inner older (.blank :: later)⟩ 1 =
      ⟨.halted .accept, cursor input before ou remaining iu inner older (bitToSymbol b :: later)⟩ := by rfl
  simpa only [show 1 + input.length + 1 + before.length + 1 = input.length + before.length + 3 by omega] using
    chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4

theorem seek_transition (q next : Fin 7) (s : Symbol) (hn : (seek.transition q s).nextState = .running next) :
    machine.transition (seekEmbed q) s =
      ⟨.running (seekEmbed next), (seek.transition q s).write, (seek.transition q s).move⟩ := by
  have h : q.val < 5 := by
    by_cases h : q.val < 5
    · exact h
    have he : q.val = 5 ∨ q.val = 6 := by omega
    rcases he with he | he <;> simp [seek, he] at hn
  simp [machine, seekEmbed, h, hn, Subroutine.mapState]

theorem body_transition (b : Bool) (q : Fin 10) (s : Symbol) : machine.transition (bodyEmbed b q) s =
    ⟨Subroutine.mapState (bodyEmbed b) MachineState.halted ((body b).transition q s).nextState,
      ((body b).transition q s).write, ((body b).transition q s).move⟩ := by
  cases b <;> simp [machine, bodyEmbed, show ¬ 7 + q.val < 5 by omega, show ¬ 7 + q.val < 7 by omega,
    show 7 + q.val < 17 by omega, show ¬ 17 + q.val < 5 by omega, show ¬ 17 + q.val < 7 by omega,
    show ¬ 17 + q.val < 17 by omega]

theorem enter (b : Bool) (input before : BitString) (ou remaining iu inner : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, cursor input before ou remaining iu inner older (bitToSymbol b :: later)⟩
      (input.length + before.length + 4) =
      ⟨.running (bodyEmbed b (body b).start), ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ := by
  have ht := seek_run b input before ou remaining iu inner older later
  have hm := Subroutine.steps_running seek machine seekEmbed (fun q s next => seek_transition q next s) _ _ _ (congrArg Config.state ht)
  rw [ht] at hm
  have hd : steps machine ⟨.running (seekEmbed (done b)), ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ 1 =
      ⟨.running (bodyEmbed b (body b).start), ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ := by cases b <;> rfl
  simpa only [Subroutine.mapConfig, Subroutine.mapState, seekEmbed,
    show input.length + before.length + 3 + 1 = input.length + before.length + 4 by omega] using chain hm hd

theorem success (b : Bool) (input before : BitString) (ou remaining iu inner ou' remaining' iu' inner' : Nat)
    (older later : List Symbol) (t : Nat)
    (hc : steps ProductCounter.machine ⟨.running 0, ProductCounter.layout ou remaining iu inner older (tail input before later)⟩ t =
      ⟨.halted .accept, ProductCounter.layout ou' remaining' iu' inner' older (tail input before later)⟩) :
    ∃ k, k ≤ 2 * input.length + 2 * before.length + t + 7 ∧
      steps machine ⟨.running 0, cursor input before ou remaining iu inner older (bitToSymbol b :: later)⟩ k =
        ⟨.halted .accept, cursor input before ou' remaining' iu' inner' older (bitToSymbol b :: later)⟩ := by
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs ProductCounter.machine (home b) _ _ _ t (input.length + before.length + 3) .accept hc
    (home_run b input before ou' remaining' iu' inner' older later)
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run (body b) machine (bodyEmbed b) MachineState.halted
    (body_transition b) _ _ a .accept ht
  exact ⟨input.length + before.length + 4 + k, by omega, chain (enter b input before ou remaining iu inner older later) hu⟩

theorem exhausted (b : Bool) (input before : BitString) (ou width : Nat) (older later : List Symbol) :
    ∃ k, k ≤ input.length + before.length + width + ou + 7 ∧
      (steps machine ⟨.running 0, cursor input before ou 0 width 0 older (bitToSymbol b :: later)⟩ k).state = .halted .reject := by
  obtain ⟨a, ha, ht⟩ := seq_bounded_reject ProductCounter.machine (home b) _ _ _ (ProductCounter.empty ou width older (tail input before later))
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run (body b) machine (bodyEmbed b) MachineState.halted (body_transition b) _ _ a .reject ht
  refine ⟨input.length + before.length + 4 + k, by omega, ?_⟩
  rw [steps_add, enter, hu]

def atDigits (input before : BitString) (c : ProductCounter.Digits) (older right : List Symbol) : Tape :=
  cursor input before c.outerUsed c.outerRemaining c.innerUsed c.innerRemaining older right

theorem spend (b : Bool) (input before : BitString) (c d : ProductCounter.Digits)
    (older later : List Symbol) (hs : ProductCounter.Spend c d) :
    ∃ k, k ≤ 2 * input.length + 2 * before.length + 2 * c.width + 2 * c.height + 14 ∧
      steps machine ⟨.running 0, atDigits input before c older (bitToSymbol b :: later)⟩ k =
        ⟨.halted .accept, atDigits input before d older (bitToSymbol b :: later)⟩ := by
  cases hs with
  | consume ou remaining iu inner =>
    obtain ⟨k, hk, ht⟩ := success b input before ou remaining iu (inner + 1) ou remaining (iu + 1) inner older later _
      (ProductCounter.consume ou remaining iu inner older (tail input before later))
    exact ⟨k, by simp only [ProductCounter.Digits.width, ProductCounter.Digits.height]; omega, ht⟩
  | refill ou remaining width =>
    obtain ⟨k, hk, ht⟩ := success b input before ou (remaining + 1) (width + 1) 0 (ou + 1) remaining 1 width older later _
      (ProductCounter.refill ou remaining width older (tail input before later))
    exact ⟨k, by simp only [ProductCounter.Digits.width, ProductCounter.Digits.height]; omega, ht⟩

end PNP.TM.CertificateCredit
