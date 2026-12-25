import PNP.Complexity.TableauRow

/-! Local Boolean constraints for one actual finite-window machine step.
The transition alternatives enumerate only head positions and finite machine
rows. Separate frame constraints preserve every non-head cell. -/
namespace PNP.Complexity.TableauStep

open PNP.TM PNP.Problems
open CNF LocalConstraints FiniteWindow Encoding

def states (n : Nat) : List (MachineState n) :=
  (List.finRange n).map MachineState.running ++ [.halted .accept, .halted .reject]

def symbols : List Symbol := [.zero, .one, .blank, .mark]

theorem mem_states (q : MachineState n) : q ∈ states n := by
  cases q with
  | running q => simp [states]
  | halted h => cases h <;> simp [states]

theorem mem_symbols (s : Symbol) : s ∈ symbols := by cases s <;> simp [symbols]

def actions (M : EffNTM n) : MachineState n → Symbol → List (Transition n)
  | .running q, s => M.choices q s
  | .halted h, s => [⟨.halted h, s, .stay⟩]

def fits (width head : Nat) : Direction → Bool
  | .left => decide (0 < head)
  | .right => decide (head + 1 < width)
  | .stay => true

theorem fits_iff (t : Tape) (width : Nat) (hw : (cells t).length = width) (d : Direction) :
    fits width (position t) d = true ↔ Fits t d := by
  cases d <;> simp [fits, Fits, hw]

def term (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) : Term :=
  [⟨old + encodeMachineState q, true⟩,
   ⟨TableauRow.headBase old n + head, true⟩,
   ⟨TableauRow.cellBase old n width head + encodeSymbol s, true⟩,
   ⟨next + encodeMachineState tr.nextState, true⟩,
   ⟨TableauRow.headBase next n + nextPosition head tr.move, true⟩,
   ⟨TableauRow.cellBase next n width head + encodeSymbol tr.write, true⟩]

def choices (M : EffNTM n) (old next width : Nat) : Constraint :=
  (List.range width).flatMap fun head =>
    (states n).flatMap fun q => symbols.flatMap fun s =>
      ((actions M q s).filter (fun tr => fits width head tr.move)).map (term old next width q head s)

def frame (head before after : Nat) : Constraint :=
  [[⟨head, true⟩], [⟨before, false⟩, ⟨after, false⟩], [⟨before, true⟩, ⟨after, true⟩]]

def frames (old next n width : Nat) : System :=
  (List.range width).flatMap fun i => symbols.map fun s =>
    frame (TableauRow.headBase old n + i)
      (TableauRow.cellBase old n width i + encodeSymbol s)
      (TableauRow.cellBase next n width i + encodeSymbol s)

def constraints (M : EffNTM n) (old next width : Nat) : System :=
  choices M old next width :: frames old next n width

theorem frame_eval (σ : Assignment) (head before after : Nat) :
    (frame head before after).eval σ = true ↔ σ head = true ∨ σ before = σ after := by
  cases hh : σ head <;> cases hb : σ before <;> cases ha : σ after <;>
    simp [frame, Constraint.eval, Term.eval, Literal.eval, hh, hb, ha]

theorem choices_eval (σ : Assignment) (M : EffNTM n) (old next width : Nat) :
    (choices M old next width).eval σ = true ↔
      ∃ head, head < width ∧ ∃ q : MachineState n, ∃ s : Symbol,
        ∃ tr ∈ actions M q s, fits width head tr.move = true ∧
          (term old next width q head s tr).eval σ = true := by
  simp only [choices, Constraint.eval, List.any_eq_true, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨t, ⟨i, hi, q, _, s, _, tr, ⟨hm, hf⟩, rfl⟩, ht⟩
    exact ⟨i, hi, q, s, tr, hm, hf, ht⟩
  · rintro ⟨i, hi, q, s, tr, hm, hf, ht⟩
    exact ⟨_, ⟨i, hi, q, mem_states q, s, mem_symbols s, tr, ⟨hm, hf⟩, rfl⟩, ht⟩

theorem next_lt {width head : Nat} {d : Direction} (hi : head < width)
    (h : fits width head d = true) : nextPosition head d < width := by
  cases d <;> simp only [fits, nextPosition, decide_eq_true_eq] at h ⊢ <;> omega

theorem term_eval (σ : Assignment) (old next width : Nat) {a b : Config n}
    (ha : TableauRow.Represents σ old width a) (hb : TableauRow.Represents σ next width b)
    (q : MachineState n) (head : Nat) (hi : head < width) (s : Symbol) (tr : Transition n)
    (hf : fits width head tr.move = true) :
    (term old next width q head s tr).eval σ = true ↔
      a.state = q ∧ position a.tape = head ∧ Tape.getAt (cells a.tape) head = s ∧
      b.state = tr.nextState ∧ position b.tape = nextPosition head tr.move ∧
      Tape.getAt (cells b.tape) head = tr.write := by
  simp only [term, Term.eval, List.all_cons, List.all_nil, Literal.eval,
    ↓reduceIte, Bool.and_true, Bool.and_eq_true]
  rw [ha.state_bit, ha.head_bit hi, ha.cell_bit ⟨head, hi⟩ s,
    hb.state_bit, hb.head_bit (next_lt hi hf), hb.cell_bit ⟨head, hi⟩ tr.write]

theorem frames_eval (σ : Assignment) (old next width : Nat) {a b : Config n}
    (ha : TableauRow.Represents σ old width a) (hb : TableauRow.Represents σ next width b) :
    (frames old next n width).eval σ = true ↔
      ∀ i, i < width → i ≠ position a.tape →
        Tape.getAt (cells b.tape) i = Tape.getAt (cells a.tape) i := by
  simp only [frames, System.eval, List.all_flatMap, List.all_map, List.all_eq_true,
    List.mem_range, Function.comp_apply, frame_eval]
  constructor
  · intro h i hi hne
    have hx := h i hi (Tape.getAt (cells a.tape) i) (mem_symbols _)
    rcases hx with hx | hx
    · exact False.elim (hne ((ha.head_bit hi).mp hx).symm)
    · apply (hb.cell_bit ⟨i, hi⟩ _).mp
      rw [← hx]
      exact (ha.cell_bit ⟨i, hi⟩ _).mpr rfl
  · intro h i hi s _
    by_cases he : i = position a.tape
    · exact Or.inl ((ha.head_bit hi).mpr he.symm)
    · apply Or.inr
      have hs := h i hi he
      have hbefore := ha.cell_bit ⟨i, hi⟩ s
      have hafter := hb.cell_bit ⟨i, hi⟩ s
      cases hx : σ (TableauRow.cellBase old n width i + encodeSymbol s) <;>
        cases hy : σ (TableauRow.cellBase next n width i + encodeSymbol s) <;>
        simp only [hx, hy, Bool.false_eq_true, Bool.true_eq, false_iff, true_iff] at hbefore hafter ⊢
      · exact False.elim (hbefore (hs.symm.trans hafter))
      · exact False.elim (hafter (hs.trans hbefore))

theorem actions_edge (M : EffNTM n) (a b : Config n) :
    (∃ tr ∈ actions M a.state a.tape.read,
      Fits a.tape tr.move ∧ b.state = tr.nextState ∧
      cells b.tape = (cells a.tape).set (position a.tape) tr.write ∧
      position b.tape = nextPosition (position a.tape) tr.move) ↔ WindowHistory.Edge M a b := by
  cases hs : a.state with
  | running q => simp only [actions, WindowHistory.Edge, hs]
  | halted h =>
      simp only [actions, List.mem_singleton, exists_eq_left, WindowHistory.Edge, hs]
      constructor
      · rintro ⟨_, hbs, hc, hp⟩
        have hcell : cells b.tape = cells a.tape := by
          rw [hc, ← write_cells, Tape.write_read]
        have ht := FiniteWindow.injective hcell hp
        have hstate : b.state = a.state := hbs.trans hs.symm
        cases a
        cases b
        simp only at ht hstate
        cases ht
        cases hstate
        rfl
      · rintro rfl
        exact ⟨True.intro, hs, write_cells b.tape b.tape.read, rfl⟩

/-- Two represented rows satisfy the local step constraints exactly when
they form an actual legal finite-window edge, including halted padding. -/
theorem constraints_eval (σ : Assignment) (M : EffNTM n) (old next width : Nat)
    {a b : Config n} (ha : TableauRow.Represents σ old width a)
    (hb : TableauRow.Represents σ next width b) :
    (constraints M old next width).eval σ = true ↔ WindowHistory.Edge M a b := by
  simp only [constraints, System.eval, List.all_cons, Bool.and_eq_true]
  change (Constraint.eval σ (choices M old next width) = true ∧
    System.eval σ (frames old next n width) = true) ↔ _
  rw [choices_eval, frames_eval σ old next width ha hb, ← actions_edge]
  have hlen : (cells b.tape).length = (cells a.tape).length := hb.1.trans ha.1.symm
  constructor
  · rintro ⟨⟨head, hi, q, s, tr, hm, hf, ht⟩, hframe⟩
    obtain ⟨hstate, hpos, hread, hbs, hbp, hbw⟩ :=
      (term_eval σ old next width ha hb q head hi s tr hf).mp ht
    subst q
    subst head
    have hread' : a.tape.read = s := (getAt_read a.tape).symm.trans hread
    subst s
    refine ⟨tr, by simpa only [getAt_read] using hm,
      (fits_iff a.tape width ha.1 tr.move).mp hf, hbs, ?_, hbp⟩
    apply (set_iff (cells a.tape) (cells b.tape) (position a.tape) tr.write hlen (position_lt a.tape)).mpr
    exact ⟨hbw, fun i hi hne => hframe i (by rw [← ha.1]; exact hi) hne⟩
  · rintro ⟨tr, hm, hf, hbs, hc, hbp⟩
    have hfit := (fits_iff a.tape width ha.1 tr.move).mpr hf
    have hi : position a.tape < width := ha.2.2.1.1
    obtain ⟨hw, hframe⟩ :=
      (set_iff (cells a.tape) (cells b.tape) (position a.tape) tr.write hlen (position_lt a.tape)).mp hc
    constructor
    · refine ⟨position a.tape, hi, a.state, a.tape.read, tr, hm, hfit, ?_⟩
      apply (term_eval σ old next width ha hb _ _ hi _ tr hfit).mpr
      exact ⟨rfl, rfl, getAt_read a.tape, hbs, hbp, hw⟩
    · exact fun i hi hne => hframe i (by rw [ha.1]; exact hi) hne

theorem decoded_step (σ : Assignment) (M : EffNTM n) (old next width : Nat)
    (ha : (TableauRow.constraints old n width).eval σ = true)
    (hb : (TableauRow.constraints next n width).eval σ = true)
    (hstep : (constraints M old next width).eval σ = true) :
    ∃ a b : Config n, TableauRow.Represents σ old width a ∧
      TableauRow.Represents σ next width b ∧ WindowHistory.Edge M a b := by
  obtain ⟨a, ha⟩ := TableauRow.exists_configuration σ old n width ha
  obtain ⟨b, hb⟩ := TableauRow.exists_configuration σ next n width hb
  exact ⟨a, b, ha, hb, (constraints_eval σ M old next width ha hb).mp hstep⟩

theorem states_length (n : Nat) : (states n).length = n + 2 := by simp [states]

theorem actions_length (M : EffNTM n) (q : MachineState n) (s : Symbol) :
    (actions M q s).length ≤ M.fanout + 1 := by
  cases q with
  | running q => exact Nat.le_trans (M.choices_length_le q s) (Nat.le_succ _)
  | halted h => simp [actions]

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) : (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have hr := ih (fun y hy => h y (by simp [hy]))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def choiceBound (M : EffNTM n) (width : Nat) : Nat := width * ((n + 2) * (4 * (M.fanout + 1)))

theorem choices_length (M : EffNTM n) (old next width : Nat) :
    (choices M old next width).length ≤ choiceBound M width := by
  unfold choices choiceBound
  apply Nat.le_trans (flatMap_length_le _ _ ((n + 2) * (4 * (M.fanout + 1))) ?_)
    (by simp)
  intro head _
  apply Nat.le_trans (flatMap_length_le _ _ (4 * (M.fanout + 1)) ?_) (by simp only [states_length, Nat.le_refl])
  intro q _
  apply Nat.le_trans (flatMap_length_le _ _ (M.fanout + 1) ?_) (by simp [symbols])
  intro s _
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (actions_length M q s)

theorem term_length (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol)
    (tr : Transition n) : (term old next width q head s tr).length = 6 := rfl

theorem choices_weight (M : EffNTM n) (old next width : Nat) :
    weight (choices M old next width) = 6 * (choices M old next width).length := by
  have hh : ∀ c : Constraint, (∀ t ∈ c, t.length = 6) → weight c = 6 * c.length := by
    intro c hc
    induction c with
    | nil => rfl
    | cons t c ih =>
        have ht := hc t (by simp)
        have hr := ih (fun t ht => hc t (by simp [ht]))
        simp [weight, ht, hr, Nat.mul_add, Nat.add_comm]
  apply hh
  intro t ht
  simp only [choices, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨head, _, q, _, s, _, tr, _, rfl⟩ := ht
  rfl

theorem frames_length (old next n width : Nat) : (frames old next n width).length = 4 * width := by
  have hh : ∀ xs : List Nat,
      (xs.flatMap fun i => symbols.map fun s =>
        frame (TableauRow.headBase old n + i)
          (TableauRow.cellBase old n width i + encodeSymbol s)
          (TableauRow.cellBase next n width i + encodeSymbol s)).length = 4 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map,
          show symbols.length = 4 from rfl, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
  exact (hh (List.range width)).trans (by rw [List.length_range])

theorem frames_alternatives (old next n width : Nat) : alternatives (frames old next n width) = 12 * width := by
  have hh : ∀ xs : List Nat,
      alternatives (xs.flatMap fun i => symbols.map fun s =>
        frame (TableauRow.headBase old n + i)
          (TableauRow.cellBase old n width i + encodeSymbol s)
          (TableauRow.cellBase next n width i + encodeSymbol s)) = 12 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
        change 3 + (3 + (3 + (3 + alternatives (xs.flatMap _)))) = 12 * (xs.length + 1)
        rw [ih]
        omega
  exact (hh (List.range width)).trans (by rw [List.length_range])

theorem frames_weight (old next n width : Nat) : systemWeight (frames old next n width) = 20 * width := by
  have hh : ∀ xs : List Nat,
      systemWeight (xs.flatMap fun i => symbols.map fun s =>
        frame (TableauRow.headBase old n + i)
          (TableauRow.cellBase old n width i + encodeSymbol s)
          (TableauRow.cellBase next n width i + encodeSymbol s)) = 20 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
        change 5 + (5 + (5 + (5 + systemWeight (xs.flatMap _)))) = 20 * (xs.length + 1)
        rw [ih]
        omega
  exact (hh (List.range width)).trans (by rw [List.length_range])

theorem constraints_length (M : EffNTM n) (old next width : Nat) :
    (constraints M old next width).length = 1 + 4 * width := by
  simp [constraints, frames_length, Nat.add_comm]

theorem constraints_alternatives (M : EffNTM n) (old next width : Nat) :
    alternatives (constraints M old next width) ≤ choiceBound M width + 12 * width := by
  simp only [constraints, alternatives, frames_alternatives]
  exact Nat.add_le_add_right (choices_length M old next width) _

theorem constraints_weight (M : EffNTM n) (old next width : Nat) :
    systemWeight (constraints M old next width) ≤ 6 * choiceBound M width + 20 * width := by
  simp only [constraints, systemWeight, choices_weight, frames_weight]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (choices_length M old next width)) _

def endBase (old next n width : Nat) : Nat :=
  max (TableauRow.endBase old n width) (TableauRow.endBase next n width)

theorem term_bounded (old next width : Nat) (q : MachineState n) (head : Nat)
    (hi : head < width) (s : Symbol) (tr : Transition n) (hf : fits width head tr.move = true) :
    CNF.Clause.Bounded (endBase old next n width) (term old next width q head s tr) := by
  have hq := TableauRow.state_lt q
  have hn := TableauRow.state_lt tr.nextState
  have hs := encodeSymbol_lt s
  have hw := encodeSymbol_lt tr.write
  have hp := next_lt hi hf
  have hl := Nat.le_max_left (TableauRow.endBase old n width) (TableauRow.endBase next n width)
  have hr := Nat.le_max_right (TableauRow.endBase old n width) (TableauRow.endBase next n width)
  intro l h
  simp only [term, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [endBase, TableauRow.endBase, TableauRow.cellBase, TableauRow.headBase] at * <;> omega

theorem choices_bounded (M : EffNTM n) (old next width : Nat) :
    (choices M old next width).Bounded (endBase old next n width) := by
  intro t ht
  simp only [choices, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at ht
  obtain ⟨head, hi, q, _, s, _, tr, ⟨_, hf⟩, rfl⟩ := ht
  exact term_bounded old next width q head hi s tr hf

theorem frame_bounded (head before after limit : Nat)
    (hh : head < limit) (hb : before < limit) (ha : after < limit) :
    (frame head before after).Bounded limit := by
  intro t ht l hl
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  · subst l; exact hh
  · rcases hl with rfl | rfl
    · exact hb
    · exact ha
  · rcases hl with rfl | rfl
    · exact hb
    · exact ha

theorem frames_bounded (old next n width : Nat) :
    (frames old next n width).Bounded (endBase old next n width) := by
  intro c hc
  simp only [frames, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, s, _, rfl⟩ := hc
  have hs := encodeSymbol_lt s
  have hl := Nat.le_max_left (TableauRow.endBase old n width) (TableauRow.endBase next n width)
  have hr := Nat.le_max_right (TableauRow.endBase old n width) (TableauRow.endBase next n width)
  apply frame_bounded <;>
    simp only [endBase, TableauRow.endBase, TableauRow.cellBase, TableauRow.headBase] at * <;> omega

theorem constraints_bounded (M : EffNTM n) (old next width : Nat) :
    (constraints M old next width).Bounded (endBase old next n width) := by
  intro c hc
  simp only [constraints, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact choices_bounded M old next width
  · exact frames_bounded old next n width c hc

end PNP.Complexity.TableauStep
