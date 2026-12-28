import Std
namespace Cycle1148

/-- A candidate descent is repaired to a fixed point if invalid or not improving. -/
def repair (V : Nat → Bool) (g : Nat → Nat) (x : Nat) : Nat :=
  if V (g x) = true ∧ g x < x then g x else x

theorem repair_feasible (V : Nat → Bool) (g : Nat → Nat) {x : Nat}
    (hx : V x = true) : V (repair V g x) = true := by
  unfold repair
  split
  · rename_i h
    exact h.1
  · exact hx

theorem repair_nonincrease (V : Nat → Bool) (g : Nat → Nat) (x : Nat) :
    repair V g x ≤ x := by
  unfold repair
  split
  · rename_i h
    exact Nat.le_of_lt (h.2)
  · exact Nat.le_refl x

theorem repair_changes (V : Nat → Bool) (g : Nat → Nat) (x : Nat)
    (h : V (g x) = true) (hl : g x < x) : repair V g x ≠ x := by
  have hne : g x ≠ x := Nat.ne_of_lt hl
  simp [repair, h, hl, hne]

theorem no_optimum_of_uniform_descent (V : Nat → Bool) (g : Nat → Nat)
    (hg : ∀ x, V x = true → V (g x) = true ∧ g x < x) :
    ¬ ∃ x, V x = true ∧ repair V g x = x := by
  rintro ⟨x,hx,he⟩
  exact repair_changes V g x (hg x hx).1 (hg x hx).2 he

/-- Witness-pair states with a cost independent of auxiliary witness value. -/
def repairPair {S : Type} (V : S → Bool) (c : S → Nat) (g : S → S) (s : S) : S :=
  if V (g s) = true ∧ c (g s) < c s then g s else s

theorem pair_no_optimum {S : Type} (V : S → Bool) (c : S → Nat) (g : S → S)
    (hg : ∀ s, V s = true → V (g s) = true ∧ c (g s) < c s)
    (w : S) (hw : V w = true) : repairPair V c g w ≠ w := by
  obtain ⟨hv,hl⟩ := hg w hw
  have hne : g w ≠ w := by
    intro he; rw [he] at hl; omega
  simp [repairPair, hv, hl, hne]

def choose (V : Nat → Bool) (x : Nat) (candidates : List Nat) : Nat :=
  match candidates with
  | [] => x
  | y :: ys => if V y = true ∧ y < x then y else choose V x ys

theorem choose_from_finite_descent (V : Nat → Bool) (x : Nat) (cs : List Nat)
    (h : ∃ y ∈ cs, V y = true ∧ y < x) :
    V (choose V x cs) = true ∧ choose V x cs < x := by
  induction cs with
  | nil => simpa using h
  | cons y ys ih =>
    by_cases hgood : V y = true ∧ y < x
    · simp [choose, hgood.1, hgood.2]
    · have htail : ∃ z ∈ ys, V z = true ∧ z < x := by
        obtain ⟨z,hz,hv,hl⟩ := h
        rcases List.mem_cons.mp hz with he|ht
        · subst z; exact False.elim (hgood ⟨hv,hl⟩)
        · exact ⟨z,ht,hv,hl⟩
      simpa [choose,hgood] using ih htail

theorem finite_portfolio_no_optimum (V : Nat → Bool) (L : Nat → List Nat)
    (h : ∀ x, V x = true → ∃ y ∈ L x, V y = true ∧ y < x) :
    ¬ ∃ x, V x = true ∧ repair V (fun z => choose V z (L z)) x = x :=
  no_optimum_of_uniform_descent V _ (fun x hx => choose_from_finite_descent V x _ (h x hx))

#print axioms repair_feasible
#print axioms repair_nonincrease
#print axioms repair_changes
#print axioms no_optimum_of_uniform_descent
#print axioms pair_no_optimum
#print axioms choose_from_finite_descent
#print axioms finite_portfolio_no_optimum
end Cycle1148
