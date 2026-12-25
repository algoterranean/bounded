import PNP.Problems.LocalConstraints

/-! Finite one-hot fields for local computation constraints. A field of width
count stores precisely one value below count, including all negative bits.
The construction is explicit data and uses count alternatives of count
literals; no assignments are enumerated. -/
namespace PNP.Problems.OneHot

open CNF LocalConstraints

def pattern (base count value : Nat) : Term :=
  (List.range count).map (fun i => ⟨base + i, decide (i = value)⟩)

def field (base count : Nat) : Constraint :=
  (List.range count).map (pattern base count)

def Represents (σ : Assignment) (base count value : Nat) : Prop :=
  value < count ∧ ∀ i, i < count → σ (base + i) = decide (i = value)

theorem literal_eval (σ : Assignment) (l : Literal) :
    l.eval σ = true ↔ σ l.index = l.positive := by
  cases hp : l.positive <;> cases hv : σ l.index <;> simp [Literal.eval, hp, hv]

theorem pattern_eval (σ : Assignment) (base count value : Nat) :
    (pattern base count value).eval σ = true ↔
      ∀ i, i < count → σ (base + i) = decide (i = value) := by
  simp only [pattern, Term.eval, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_apply, literal_eval]

theorem field_eval (σ : Assignment) (base count : Nat) :
    (field base count).eval σ = true ↔ ∃ value, Represents σ base count value := by
  simp only [field, Constraint.eval, List.any_map, List.any_eq_true,
    List.mem_range, Function.comp_apply, pattern_eval, Represents]

theorem Represents.active {σ : Assignment} {base count value : Nat}
    (h : Represents σ base count value) : σ (base + value) = true := by
  simpa using h.2 value h.1

theorem Represents.bit {σ : Assignment} {base count value i : Nat}
    (h : Represents σ base count value) (hi : i < count) :
    σ (base + i) = true ↔ i = value := by
  rw [h.2 i hi]
  simp

theorem Represents.unique {σ : Assignment} {base count a b : Nat}
    (ha : Represents σ base count a) (hb : Represents σ base count b) : a = b :=
  (hb.bit ha.1).mp ha.active

theorem pattern_length (base count value : Nat) : (pattern base count value).length = count := by
  simp [pattern]

theorem field_length (base count : Nat) : (field base count).length = count := by simp [field]

theorem field_weight (base count : Nat) : weight (field base count) = count * count := by
  have h : ∀ xs : List Nat, weight (xs.map (pattern base count)) = xs.length * count := by
    intro xs
    induction xs with
    | nil => simp [weight]
    | cons i xs ih => simp [weight, pattern_length, ih, Nat.add_mul, Nat.add_comm]
  simpa only [field, List.length_range] using h (List.range count)

theorem pattern_bounded (base count value : Nat) :
    CNF.Clause.Bounded (base + count) (pattern base count value) := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hi' := List.mem_range.mp hi
  simp only
  omega

theorem field_bounded (base count : Nat) : (field base count).Bounded (base + count) := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact pattern_bounded base count i

end PNP.Problems.OneHot
