import PNP.Complexity.TableauStep

/-! Complete local-constraint systems for bounded accepting computations.
The first row is pinned bit for bit and the final row must accept. All rows
and consecutive edges are explicit polynomial-size templates. Correctness
uses actual finite-window histories, not enumeration of configurations or
paths. Machine implementation of the output map remains separate. -/
namespace PNP.Complexity.TableauHistory

open PNP.TM PNP.Problems
open CNF LocalConstraints FiniteWindow

/-- Number of Boolean variables in one complete configuration row. -/
def rowWidth (n width : Nat) : Nat := n + 2 + 5 * width
def base (n width time : Nat) : Nat := time * rowWidth n width
def variables (n width clock : Nat) : Nat := (clock + 1) * rowWidth n width

def pin (base width : Nat) (c : Config n) : Constraint :=
  [(List.range (rowWidth n width)).map fun j => ⟨base + j, TableauRow.encode width c j⟩]

def finish (base n : Nat) : Constraint := [[⟨base + n, true⟩]]

def rows (n width clock : Nat) : System :=
  (List.range (clock + 1)).flatMap fun t => TableauRow.constraints (base n width t) n width

def steps (M : EffNTM n) (width clock : Nat) : System :=
  (List.range clock).flatMap fun t =>
    TableauStep.constraints M (base n width t) (base n width (t + 1)) width

def constraints (M : EffNTM n) (width clock : Nat) (first : Config n) : System :=
  pin 0 width first :: finish (base n width clock) n :: (rows n width clock ++ steps M width clock)

theorem rowWidth_pos (n width : Nat) : 0 < rowWidth n width := by simp only [rowWidth]; omega

theorem pin_eval (σ : Assignment) (base width : Nat) (c : Config n) :
    (pin base width c).eval σ = true ↔
      ∀ j, j < rowWidth n width → σ (base + j) = TableauRow.encode width c j := by
  simp only [pin, Constraint.eval, List.any_cons, List.any_nil, Bool.or_false,
    Term.eval, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply, OneHot.literal_eval]

theorem pin_represents (σ : Assignment) (base width : Nat) (c : Config n)
    (hw : (cells c.tape).length = width) (h : (pin base width c).eval σ = true) :
    TableauRow.Represents σ base width c :=
  TableauRow.represents_of_encoding σ base width c hw ((pin_eval σ base width c).mp h)

theorem finish_eval (σ : Assignment) (base width : Nat) (c : Config n)
    (h : TableauRow.Represents σ base width c) :
    (finish base n).eval σ = true ↔ c.state = .halted .accept := by
  simp only [finish, Constraint.eval, List.any_cons, List.any_nil, Bool.or_false,
    Term.eval, List.all_cons, List.all_nil, Bool.and_true, Literal.eval, ↓reduceIte]
  exact h.state_bit (.halted .accept)

theorem rows_eval (σ : Assignment) (n width clock : Nat) :
    (rows n width clock).eval σ = true ↔
      ∀ t, t ≤ clock → (TableauRow.constraints (base n width t) n width).eval σ = true := by
  simp only [rows, System.eval, List.all_flatMap, List.all_eq_true, List.mem_range]
  constructor
  · intro h t ht; exact h t (by omega)
  · intro h t ht; exact h t (by omega)

theorem steps_eval (σ : Assignment) (M : EffNTM n) (width clock : Nat) :
    (steps M width clock).eval σ = true ↔
      ∀ t, t < clock → (TableauStep.constraints M (base n width t) (base n width (t + 1)) width).eval σ = true := by
  simp only [steps, System.eval, List.all_flatMap, List.all_eq_true, List.mem_range]

theorem constraints_eval (σ : Assignment) (M : EffNTM n) (width clock : Nat) (first : Config n) :
    (constraints M width clock first).eval σ = true ↔
      (pin 0 width first).eval σ = true ∧ (finish (base n width clock) n).eval σ = true ∧
      (rows n width clock).eval σ = true ∧ (steps M width clock).eval σ = true := by
  simp only [constraints, System.eval, List.all_cons, List.all_append, Bool.and_eq_true]

/-- Extract the finite row family of a history. The total function's values
after the clock are unused. This proof does not construct the SAT instance. -/
theorem reach_rows (M : EffNTM n) {first last : Config n} {clock : Nat}
    (h : WindowHistory.Reach M first last clock) :
    ∃ row : Nat → Config n, row 0 = first ∧ row clock = last ∧
      (∀ t, t < clock → WindowHistory.Edge M (row t) (row (t + 1))) ∧
      (∀ t, t ≤ clock → (cells (row t).tape).length = (cells first.tape).length) := by
  induction clock generalizing last with
  | zero =>
      have he : last = first := h
      exact ⟨fun _ => first, rfl, he.symm, by omega, fun _ _ => rfl⟩
  | succ clock ih =>
      obtain ⟨mid, hmid, hlast⟩ := h
      obtain ⟨row, hzero, hend, hedge, hwidth⟩ := ih hmid
      let extended : Nat → Config n := fun t => if t = clock + 1 then last else row t
      refine ⟨extended, ?_, ?_, ?_, ?_⟩
      · simpa only [extended, show ¬ 0 = clock + 1 by omega, ↓reduceIte] using hzero
      · simp only [extended, ↓reduceIte]
      · intro t ht
        by_cases he : t = clock
        · subst t
          simpa only [extended, show ¬ clock = clock + 1 by omega, ↓reduceIte, hend] using hlast
        · simpa only [extended, show ¬ t = clock + 1 by omega,
            show ¬ t + 1 = clock + 1 by omega, ↓reduceIte] using hedge t (by omega)
      · intro t ht
        by_cases he : t = clock + 1
        · simp only [extended, he, ↓reduceIte]
          exact (WindowHistory.edge_width M hlast).trans (WindowHistory.reach_width M hmid)
        · simpa only [extended, he, ↓reduceIte] using hwidth t (by omega)

theorem rows_reach (M : EffNTM n) (row : Nat → Config n) (clock : Nat)
    (h : ∀ t, t < clock → WindowHistory.Edge M (row t) (row (t + 1))) :
    WindowHistory.Reach M (row 0) (row clock) clock := by
  have hh : ∀ t, t ≤ clock → WindowHistory.Reach M (row 0) (row t) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro ht; exact ⟨row t, ih (by omega), h t (by omega)⟩
  exact hh clock (Nat.le_refl _)

/-- One canonical assignment simultaneously represents every row. Quotient
and remainder select disjoint fixed-width row intervals. -/
def assignment (width : Nat) (row : Nat → Config n) : Assignment := fun j =>
  TableauRow.encode width (row (j / rowWidth n width)) (j % rowWidth n width)

theorem assignment_bit (width : Nat) (row : Nat → Config n) (time j : Nat)
    (hj : j < rowWidth n width) :
    assignment width row (base n width time + j) = TableauRow.encode width (row time) j := by
  have hd : (time * rowWidth n width + j) / rowWidth n width = time := by
    rw [Nat.mul_comm time, Nat.mul_add_div (rowWidth_pos n width), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hm : (time * rowWidth n width + j) % rowWidth n width = j := by
    rw [Nat.mul_comm time, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [assignment, base, hd, hm]

theorem assignment_represents (width : Nat) (row : Nat → Config n) (time : Nat)
    (h : (cells (row time).tape).length = width) :
    TableauRow.Represents (assignment width row) (base n width time) width (row time) :=
  TableauRow.represents_of_encoding _ _ width (row time) h (assignment_bit width row time)

/-- Every satisfying assignment yields a full actual accepting history. All
rows are decoded from that assignment and the pinned first row is exact. -/
theorem sound (σ : Assignment) (M : EffNTM n) (width clock : Nat) (first : Config n)
    (hw : (cells first.tape).length = width) (h : (constraints M width clock first).eval σ = true) :
    ∃ last, WindowHistory.Reach M first last clock ∧ last.state = .halted .accept := by
  obtain ⟨hpin, hfinish, hrows, hsteps⟩ := (constraints_eval σ M width clock first).mp h
  have hr : ∀ t, t ≤ clock → ∃ c : Config n, TableauRow.Represents σ (base n width t) width c := by
    intro t ht
    exact TableauRow.exists_configuration σ _ n width ((rows_eval σ n width clock).mp hrows t ht)
  let row : Nat → Config n := fun t => if ht : t ≤ clock then Classical.choose (hr t ht) else first
  have hrep : ∀ t, t ≤ clock → TableauRow.Represents σ (base n width t) width (row t) := by
    intro t ht
    simp only [row, dif_pos ht]
    exact Classical.choose_spec (hr t ht)
  have hrepZero : TableauRow.Represents σ 0 width (row 0) := by
    simpa only [base, Nat.zero_mul] using hrep 0 (by omega)
  have hzero : row 0 = first := hrepZero.unique (pin_represents σ 0 width first hw hpin)
  have hedges : ∀ t, t < clock → WindowHistory.Edge M (row t) (row (t + 1)) := by
    intro t ht
    exact (TableauStep.constraints_eval σ M _ _ width (hrep t (by omega)) (hrep (t + 1) (by omega))).mp
      ((steps_eval σ M width clock).mp hsteps t ht)
  have hreach := rows_reach M row clock hedges
  rw [hzero] at hreach
  exact ⟨row clock, hreach, (finish_eval σ _ width (row clock) (hrep clock (Nat.le_refl _))).mp hfinish⟩

/-- Every actual accepting history yields one global satisfying assignment,
including the two endpoint constraints and every intermediate row and edge. -/
theorem complete (M : EffNTM n) (width clock : Nat) (first : Config n)
    (hw : (cells first.tape).length = width)
    (h : ∃ last, WindowHistory.Reach M first last clock ∧ last.state = .halted .accept) :
    ∃ σ, (constraints M width clock first).eval σ = true := by
  obtain ⟨last, hreach, hacc⟩ := h
  obtain ⟨row, hzero, hend, hedge, hwidth⟩ := reach_rows M hreach
  have hrep : ∀ t, t ≤ clock → TableauRow.Represents (assignment width row) (base n width t) width (row t) :=
    fun t ht => assignment_represents width row t ((hwidth t ht).trans hw)
  refine ⟨assignment width row, (constraints_eval _ M width clock first).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · apply (pin_eval _ 0 width first).mpr
    intro j hj
    have hh := assignment_bit width row 0 j hj
    simpa only [base, Nat.zero_mul, Nat.zero_add, hzero] using hh
  · apply (finish_eval _ _ width (row clock) (hrep clock (Nat.le_refl _))).mpr
    rw [hend, hacc]
  · exact (rows_eval _ n width clock).mpr (fun t ht => (hrep t ht).valid)
  · apply (steps_eval _ M width clock).mpr
    intro t ht
    exact (TableauStep.constraints_eval _ M _ _ width (hrep t (by omega)) (hrep (t + 1) (by omega))).mpr (hedge t ht)

theorem satisfiable_iff (M : EffNTM n) (width clock : Nat) (first : Config n)
    (hw : (cells first.tape).length = width) :
    (∃ σ, (constraints M width clock first).eval σ = true) ↔
      ∃ last, WindowHistory.Reach M first last clock ∧ last.state = .halted .accept :=
  ⟨fun ⟨σ, h⟩ => sound σ M width clock first hw h, complete M width clock first hw⟩

/-- Instantiation on the concrete padded raw-input tape. No row encoding,
initialization, acceptance or assignment-completeness premise remains. -/
theorem acceptsWithin_iff (M : EffNTM n) (input : PNP.Strings.BitString) (clock : Nat) :
    (∃ σ, (constraints M (WindowHistory.width input clock) clock (WindowHistory.initial M input clock)).eval σ = true) ↔
      M.acceptsWithin input clock = true :=
  (satisfiable_iff M _ clock _ (WindowHistory.initial_width M input clock)).trans
    (WindowHistory.accepting_iff M input clock)

end PNP.Complexity.TableauHistory
