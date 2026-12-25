import PNP.Complexity.TableauHistory

/-! Global variable bounds and polynomial structural counts for the complete
bounded-history constraint generator. Counts include both endpoint pins,
every valid row and every local transition/frame constraint. -/
namespace PNP.Complexity.TableauHistory

open PNP.TM PNP.Problems CNF LocalConstraints

theorem row_end (n width time : Nat) :
    TableauRow.endBase (base n width time) n width = base n width (time + 1) := by
  simp only [TableauRow.endBase, base, rowWidth, Nat.add_mul, Nat.one_mul]
  omega

theorem base_mono (n width : Nat) {a b : Nat} (h : a ≤ b) : base n width a ≤ base n width b :=
  Nat.mul_le_mul_right _ h

theorem rows_bounded (n width clock : Nat) : (rows n width clock).Bounded (variables n width clock) := by
  intro c hc
  simp only [rows, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨t, ht, hc⟩ := hc
  apply Constraint.bounded_mono (TableauRow.constraints_bounded (base n width t) n width c hc)
  rw [row_end]
  exact base_mono n width (by omega)

theorem steps_bounded (M : EffNTM n) (width clock : Nat) :
    (steps M width clock).Bounded (variables n width clock) := by
  intro c hc
  simp only [steps, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨t, ht, hc⟩ := hc
  apply Constraint.bounded_mono (TableauStep.constraints_bounded M _ _ width c hc)
  simp only [TableauStep.endBase, row_end, Nat.max_le]
  exact ⟨base_mono n width (by omega), base_mono n width (by omega)⟩

theorem pin_bounded (base width : Nat) (c : Config n) :
    (pin base width c).Bounded (base + rowWidth n width) := by
  intro t ht l hl
  simp only [pin, List.mem_singleton] at ht
  subst t
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  have hj' := List.mem_range.mp hj
  simp only
  omega

theorem finish_bounded (n width clock : Nat) :
    (finish (base n width clock) n).Bounded (variables n width clock) := by
  intro t ht l hl
  simp only [finish, List.mem_singleton] at ht
  subst t
  simp only [List.mem_singleton] at hl
  subst l
  simp only [base, variables, rowWidth, Nat.add_mul, Nat.one_mul]
  omega

theorem constraints_bounded (M : EffNTM n) (width clock : Nat) (first : Config n) :
    (constraints M width clock first).Bounded (variables n width clock) := by
  intro c hc
  simp only [constraints, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl | rfl | hc | hc
  · apply Constraint.bounded_mono (pin_bounded 0 width first)
    have h := Nat.mul_le_mul_right (rowWidth n width) (show 1 ≤ clock + 1 by omega)
    simpa only [Nat.zero_add, Nat.one_mul] using h
  · exact finish_bounded n width clock
  · exact rows_bounded n width clock c hc
  · exact steps_bounded M width clock c hc

private theorem flatMap_measure {α : Type} (μ : System → Nat)
    (hzero : μ [] = 0) (hadd : ∀ a b, μ (a ++ b) = μ a + μ b)
    (xs : List α) (f : α → System) (bound : Nat) (h : ∀ x ∈ xs, μ (f x) = bound) :
    μ (xs.flatMap f) = xs.length * bound := by
  induction xs with
  | nil => simpa using hzero
  | cons x xs ih =>
      have hx := h x (by simp)
      have hr := ih (fun y hy => h y (by simp [hy]))
      simp only [List.flatMap_cons, hadd, hx, hr, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem flatMap_measure_le {α : Type} (μ : System → Nat)
    (hzero : μ [] = 0) (hadd : ∀ a b, μ (a ++ b) = μ a + μ b)
    (xs : List α) (f : α → System) (bound : Nat) (h : ∀ x ∈ xs, μ (f x) ≤ bound) :
    μ (xs.flatMap f) ≤ xs.length * bound := by
  induction xs with
  | nil => simp [hzero]
  | cons x xs ih =>
      have hx := h x (by simp)
      have hr := ih (fun y hy => h y (by simp [hy]))
      simp only [List.flatMap_cons, hadd, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def rowWeight (n width : Nat) : Nat := (n + 2) * (n + 2) + width * width + 16 * width

theorem rows_length (n width clock : Nat) : (rows n width clock).length = (clock + 1) * (width + 2) := by
  exact (flatMap_measure List.length rfl (fun _ _ => List.length_append) _ _ (width + 2)
    (fun _ _ => TableauRow.constraints_length _ n width)).trans (by simp)

theorem rows_alternatives (n width clock : Nat) : alternatives (rows n width clock) = variables n width clock := by
  exact (flatMap_measure alternatives rfl alternatives_append _ _ (rowWidth n width)
    (fun _ _ => TableauRow.constraints_alternatives _ n width)).trans (by simp [variables])

theorem rows_weight (n width clock : Nat) : systemWeight (rows n width clock) = (clock + 1) * rowWeight n width := by
  exact (flatMap_measure systemWeight rfl systemWeight_append _ _ (rowWeight n width)
    (fun _ _ => TableauRow.constraints_weight _ n width)).trans (by simp)

theorem steps_length (M : EffNTM n) (width clock : Nat) : (steps M width clock).length = clock * (1 + 4 * width) := by
  exact (flatMap_measure List.length rfl (fun _ _ => List.length_append) _ _ (1 + 4 * width)
    (fun _ _ => TableauStep.constraints_length M _ _ width)).trans (by simp)

theorem steps_alternatives (M : EffNTM n) (width clock : Nat) :
    alternatives (steps M width clock) ≤ clock * (TableauStep.choiceBound M width + 12 * width) := by
  exact Nat.le_trans (flatMap_measure_le alternatives rfl alternatives_append _ _ _
    (fun _ _ => TableauStep.constraints_alternatives M _ _ width)) (by simp)

theorem steps_weight (M : EffNTM n) (width clock : Nat) :
    systemWeight (steps M width clock) ≤ clock * (6 * TableauStep.choiceBound M width + 20 * width) := by
  exact Nat.le_trans (flatMap_measure_le systemWeight rfl systemWeight_append _ _ _
    (fun _ _ => TableauStep.constraints_weight M _ _ width)) (by simp)

def countBound (width clock : Nat) : Nat := 2 + (clock + 1) * (width + 2) + clock * (1 + 4 * width)
def alternativeBound (M : EffNTM n) (width clock : Nat) : Nat :=
  2 + variables n width clock + clock * (TableauStep.choiceBound M width + 12 * width)
def weightBound (M : EffNTM n) (width clock : Nat) : Nat :=
  rowWidth n width + 1 + (clock + 1) * rowWeight n width +
    clock * (6 * TableauStep.choiceBound M width + 20 * width)

theorem constraints_length (M : EffNTM n) (width clock : Nat) (first : Config n) :
    (constraints M width clock first).length = countBound width clock := by
  simp only [constraints, List.length_cons, List.length_append, rows_length, steps_length, countBound]
  omega

theorem constraints_alternatives (M : EffNTM n) (width clock : Nat) (first : Config n) :
    alternatives (constraints M width clock first) ≤ alternativeBound M width clock := by
  simp only [constraints, alternatives, pin, finish, List.length_cons, List.length_nil,
    alternatives_append, rows_alternatives, alternativeBound]
  have h := steps_alternatives M width clock
  omega

theorem constraints_weight (M : EffNTM n) (width clock : Nat) (first : Config n) :
    systemWeight (constraints M width clock first) ≤ weightBound M width clock := by
  simp only [constraints, systemWeight, pin, finish, weight, List.length_cons, List.length_nil,
    List.length_map, List.length_range, systemWeight_append, rows_weight, weightBound]
  have h := steps_weight M width clock
  omega

/-- Explicit multivariate polynomial bounding the complete source system,
including all names, alternatives, literal occurrences and constraints. -/
def sizeBound (M : EffNTM n) (width clock : Nat) : Nat :=
  variables n width clock + alternativeBound M width clock + weightBound M width clock + countBound width clock

def sizeAt (n fanout width clock : Nat) : Nat :=
  let r := n + 2 + 5 * width
  let v := (clock + 1) * r
  let b := width * ((n + 2) * (4 * (fanout + 1)))
  let rw := (n + 2) * (n + 2) + width * width + 16 * width
  v + (2 + v + clock * (b + 12 * width)) +
    (r + 1 + (clock + 1) * rw + clock * (6 * b + 20 * width)) +
    (2 + (clock + 1) * (width + 2) + clock * (1 + 4 * width))

theorem sizeBound_eq (M : EffNTM n) (width clock : Nat) :
    sizeBound M width clock = sizeAt n M.fanout width clock := rfl

theorem sizeAt_mono {n f w t N F W T : Nat} (hn : n ≤ N) (hf : f ≤ F) (hw : w ≤ W) (ht : t ≤ T) :
    sizeAt n f w t ≤ sizeAt N F W T := by
  have hr : n + 2 + 5 * w ≤ N + 2 + 5 * W := by omega
  have hv := Nat.mul_le_mul (Nat.add_le_add_right ht 1) hr
  have hb := Nat.mul_le_mul hw (Nat.mul_le_mul (Nat.add_le_add_right hn 2)
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hf 1)))
  have hrw := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hn 2) (Nat.add_le_add_right hn 2)) (Nat.mul_le_mul hw hw))
    (Nat.mul_le_mul_left 16 hw)
  have ha := Nat.add_le_add (Nat.add_le_add_left hv 2)
    (Nat.mul_le_mul ht (Nat.add_le_add hb (Nat.mul_le_mul_left 12 hw)))
  have hweight := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right hr 1) (Nat.mul_le_mul (Nat.add_le_add_right ht 1) hrw))
    (Nat.mul_le_mul ht (Nat.add_le_add (Nat.mul_le_mul_left 6 hb) (Nat.mul_le_mul_left 20 hw)))
  have hc := Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right ht 1) (Nat.add_le_add_right hw 2)) 2)
    (Nat.mul_le_mul ht (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hw) 1))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hv ha) hweight) hc

/-- When state count, fanout and clock are at most N, and the padded window
has at most 2*N+4 cells, this quartic bounds the entire local system. -/
def sizePolynomial : Polynomial := [161, 590, 601, 285, 56]

theorem sizePolynomial_eval (N : Nat) :
    sizePolynomial.eval N = sizeAt N N (2 * N + 4) N := by
  simp only [sizePolynomial, Polynomial.eval, sizeAt, Nat.mul_zero, Nat.add_zero,
    Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, Nat.mul_one, ← Nat.mul_assoc]
  omega

theorem sizeBound_polynomial (M : EffNTM n) (width clock N : Nat)
    (hn : n ≤ N) (hf : M.fanout ≤ N) (hw : width ≤ 2 * N + 4) (ht : clock ≤ N) :
    sizeBound M width clock ≤ sizePolynomial.eval N := by
  rw [sizeBound_eq, sizePolynomial_eval]
  exact sizeAt_mono hn hf hw ht

end PNP.Complexity.TableauHistory
