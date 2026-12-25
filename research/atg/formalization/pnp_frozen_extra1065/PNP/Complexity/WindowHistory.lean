import PNP.TM.FiniteWindow
import PNP.Complexity.WindowReplay
import PNP.Complexity.BoundedAcceptance

/-! Bounded accepting computation histories in fixed finite tape windows.
Local transitions state explicitly the head coordinate, written cell and
unchanged remaining cells. Their semantics is the actual effective NTM
semantics, including absorbing halts. No computation paths are enumerated. -/
namespace PNP.Complexity.WindowHistory

open PNP.TM PNP.Strings
open FiniteWindow

/-- A local tableau edge. Halted rows repeat exactly; running rows choose
one real transition and perform its indexed write and in-window movement. -/
def Edge (M : EffNTM n) (a b : Config n) : Prop :=
  match a.state with
  | .halted _ => b = a
  | .running q => ∃ tr ∈ M.choices q a.tape.read,
      Fits a.tape tr.move ∧ b.state = tr.nextState ∧
      cells b.tape = (cells a.tape).set (position a.tape) tr.write ∧
      position b.tape = nextPosition (position a.tape) tr.move

theorem edge_sound (M : EffNTM n) {a b : Config n} (h : Edge M a b) : M.stepRel a b := by
  cases hs : a.state with
  | halted s => simpa only [Edge, EffNTM.stepRel, hs] using h
  | running q =>
      simp only [Edge, hs] at h
      obtain ⟨tr, hm, hf, hb, hc, hp⟩ := h
      have ht := (action_iff a.tape b.tape tr.write tr.move hf).mpr ⟨hc, hp⟩
      simp only [EffNTM.stepRel, hs]
      refine ⟨tr, hm, ?_⟩
      cases b
      simp only at hb ht
      cases hb
      cases ht
      rfl

theorem edge_complete (M : EffNTM n) {a b : Config n} (h : M.stepRel a b)
    (hf : ∀ d, Fits a.tape d) : Edge M a b := by
  cases hs : a.state with
  | halted s => simpa only [Edge, EffNTM.stepRel, hs] using h
  | running q =>
      simp only [EffNTM.stepRel, hs] at h
      obtain ⟨tr, hm, rfl⟩ := h
      simp only [Edge, hs]
      exact ⟨tr, hm, hf tr.move, rfl, action_cells _ _ _ (hf tr.move),
        action_position _ _ _ (hf tr.move)⟩

theorem edge_width (M : EffNTM n) {a b : Config n} (h : Edge M a b) :
    (cells b.tape).length = (cells a.tape).length := by
  cases hs : a.state with
  | halted s =>
      have hb : b = a := by simpa only [Edge, hs] using h
      rw [hb]
  | running q =>
      simp only [Edge, hs] at h
      obtain ⟨tr, _, _, _, hc, _⟩ := h
      rw [hc, List.length_set]

def Reach (M : EffNTM n) : Config n → Config n → Nat → Prop
  | a, b, 0 => b = a
  | a, b, time + 1 => ∃ c, Reach M a c time ∧ Edge M c b

theorem reach_sound (M : EffNTM n) {a b : Config n} {time : Nat}
    (h : Reach M a b time) : M.reachIn a b time := by
  induction time generalizing b with
  | zero => exact h
  | succ time ih =>
      obtain ⟨c, hc, hb⟩ := h
      exact ⟨c, ih hc, edge_sound M hb⟩

theorem reach_width (M : EffNTM n) {a b : Config n} {time : Nat}
    (h : Reach M a b time) : (cells b.tape).length = (cells a.tape).length := by
  induction time generalizing b with
  | zero => rw [show b = a from h]
  | succ time ih =>
      obtain ⟨c, hc, hb⟩ := h
      exact (edge_width M hb).trans (ih hc)

/-- Transfer one real step to a safe finite window, preserving observations
and one fewer cell of protected padding. -/
theorem edge_transfer (M : EffNTM n) {a a' b : Config n} {radius : Nat}
    (ha : M.stepRel a a') (hs : b.state = a.state)
    (ht : Tape.AgreeWithin (radius + 1) b.tape a.tape)
    {older later : List Symbol} (hp : Tape.KeepsEnds (radius + 1) older later b.tape) :
    ∃ b', Edge M b b' ∧ b'.state = a'.state ∧
      Tape.AgreeWithin radius b'.tape a'.tape ∧
      Tape.KeepsEnds radius older later b'.tape := by
  cases hstate : a.state with
  | halted s =>
      have ha' : a' = a := by simpa only [EffNTM.stepRel, hstate] using ha
      subst a'
      refine ⟨b, ?_, hs, ht.mono (by omega), hp.mono (by omega)⟩
      simp only [Edge, hs, hstate]
  | running q =>
      simp only [EffNTM.stepRel, hstate] at ha
      obtain ⟨tr, hm, rfl⟩ := ha
      let b' : Config n := ⟨tr.nextState, applyMove (b.tape.write tr.write) tr.move⟩
      have hf : Fits b.tape tr.move :=
        fits_of_keepsEnds b.tape older later (hp.mono (by omega)) tr.move
      have hr : b.tape.read = a.tape.read := ht.1
      refine ⟨b', ?_, rfl, applyMove_agreeWithin (ht.write tr.write) tr.move,
        applyMove_keepsEnds (hp.write tr.write) tr.move⟩
      simp only [Edge, hs, hstate, hr]
      exact ⟨tr, hm, hf, rfl, action_cells _ _ _ hf, action_position _ _ _ hf⟩

theorem reach_transfer (M : EffNTM n) {a a' b : Config n} {time radius : Nat}
    (ha : M.reachIn a a' time) (hs : b.state = a.state)
    (ht : Tape.AgreeWithin (radius + time) b.tape a.tape)
    {older later : List Symbol} (hp : Tape.KeepsEnds (radius + time) older later b.tape) :
    ∃ b', Reach M b b' time ∧ b'.state = a'.state ∧
      Tape.AgreeWithin radius b'.tape a'.tape ∧
      Tape.KeepsEnds radius older later b'.tape := by
  induction time generalizing a' radius with
  | zero =>
      have ha' : a' = a := ha
      subst a'
      exact ⟨b, rfl, hs, ht, hp⟩
  | succ time ih =>
      obtain ⟨c, hc, ha'⟩ := ha
      obtain ⟨d, hd, hds, hdt, hdp⟩ := ih hc (radius := radius + 1)
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht)
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
      obtain ⟨b', hb', hs', ht', hp'⟩ := edge_transfer M ha' hds hdt hdp
      exact ⟨b', ⟨d, hd, hb'⟩, hs', ht', hp'⟩

def initial (M : EffNTM n) (input : BitString) (clock : Nat) : Config n :=
  ⟨.running M.start, TapeWindow.tape input clock [] []⟩

def width (input : BitString) (clock : Nat) : Nat := input.length + 2 * clock + 4

theorem initial_width (M : EffNTM n) (input : BitString) (clock : Nat) :
    (cells (initial M input clock).tape).length = width input clock := by
  cases input with
  | nil =>
      simp [initial, TapeWindow.tape, List.replicate_succ, SegmentScan.fromRight, cells, width]
      omega
  | cons bit input =>
      simp [initial, TapeWindow.tape, SegmentScan.fromRight, cells, width]
      omega

/-- Exact-length accepting histories are equivalent to standard bounded
acceptance. Absorbing halts permit all shorter accepting paths to be padded. -/
theorem accepting_iff (M : EffNTM n) (input : BitString) (clock : Nat) :
    (∃ last, Reach M (initial M input clock) last clock ∧ last.state = .halted .accept) ↔
      M.acceptsWithin input clock = true := by
  constructor
  · rintro ⟨last, hreach, hacc⟩
    obtain ⟨cs, hcs, hlen, _⟩ := M.reach_imp_runChoices M.fanout M.choices_length_le
      clock (initial M input clock) last (reach_sound M hreach)
    have hw := UniversalBoundedNP.window_replay M input clock [] [] cs hlen
    have ha : (M.runChoices (M.initConfig input) cs).state = .halted .accept := by
      rw [← hw.1]
      change (M.runChoices (initial M input clock) cs).state = _
      rw [hcs, hacc]
    exact (M.acceptsWithin_iff_bounded input clock).mpr
      ⟨cs.length, hlen, _, M.runChoices_reachIn_length cs (M.initConfig input) ha, ha⟩
  · intro h
    obtain ⟨last, hlast, hacc⟩ := (M.acceptsWithin_iff_exact input clock).mp h
    obtain ⟨b, hb, hs, _, _⟩ := reach_transfer M hlast
      (b := initial M input clock) (radius := 0) rfl
      (by simpa only [Nat.zero_add] using TapeWindow.agrees_initial input clock [] [])
      (by simpa only [Nat.zero_add] using TapeWindow.keepsEnds input clock [] [])
    exact ⟨b, hb, hs.trans hacc⟩

theorem accepting_width (M : EffNTM n) (input : BitString) (clock : Nat)
    {last : Config n} (h : Reach M (initial M input clock) last clock) :
    (cells last.tape).length = width input clock :=
  (reach_width M h).trans (initial_width M input clock)

end PNP.Complexity.WindowHistory
