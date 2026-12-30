import Std
namespace Isolation2651

/-- Arbitrary legal witness selector, not a canonical least selector. -/
theorem selector_exact {A P : Type} (D : A → Bool) (W : A → P)
    (Good : A → P → Prop)
    (yes : ∀ a,D a=true → Good a (W a))
    (complete : ∀ a w,Good a w → D a=true) :
    ∀ a, (D a=true) ↔ ∃ w,Good a w := by
  intro a
  constructor
  · intro h
    exact ⟨W a,yes a h⟩
  · rintro ⟨w,hw⟩
    exact complete a w hw

/-- Any legal mixed boundary selector forces the actual PIND law. -/
theorem arbitrary_boundary_pind {X : Type} (P : X → Prop)
    (zero : X) (half B : X→X)
    (boundary : ∀ t,P zero → ¬ P t → P (half (B t)) ∧ ¬P (B t))
    (base : P zero)
    (step : ∀ t,P (half t) → P t) : ∀ t,P t := by
  classical
  intro t
  apply Classical.byContradiction
  intro hn
  have h := boundary t base hn
  exact h.2 (step (B t) h.1)

/-- Parallel bit queries in a unique nonempty cell recover the exact
physical witness. No lexicographic minimum is assumed. -/
theorem unique_bit_reconstruct {n : Nat} (P : (Fin n→Bool) → Prop)
    (w : Fin n→Bool) (hw : P w)
    (unique : ∀ u,P u → u=w)
    (bit : Fin n→Bool)
    (answers : ∀ j,bit j=true ↔ ∃ u,P u ∧ u j=true) :
    bit=w := by
  funext j
  cases h : bit j
  · cases h' : w j
    · rfl
    · have hh := (answers j).mpr ⟨w,hw,h'⟩
      rw [h] at hh
      cases hh
  · obtain ⟨u,hu,hbit⟩ := (answers j).mp h
    rw [unique u hu] at hbit
    exact hbit.symm

/-- Pointwise first/second-moment unique-hit lower bound, purely
integer-scaled: m candidates hit a cell and m(m−1) ordered collisions. -/
theorem unique_pointwise (m : Nat) :
    m ≤ (if m=1 then 1 else 0) + m*(m-1) := by
  by_cases hm:m=0
  · subst m; decide
  · by_cases h1:m=1
    · subst m; decide
    · have h : 1≤m-1 := by omega
      have hp : m*1≤m*(m-1) := Nat.mul_le_mul_left _ h
      simp at hp
      simpa [h1] using hp

def uniqueCount (counts : List Nat) : Nat :=
  (counts.map fun m=>if m=1 then 1 else 0).sum
def collisionCount (counts : List Nat) : Nat :=
  (counts.map fun m=>m*(m-1)).sum

theorem unique_mass_bound (counts : List Nat) :
    counts.sum ≤ uniqueCount counts + collisionCount counts := by
  induction counts with
  | nil => simp
  | cons m ms ih =>
    have h := unique_pointwise m
    simp only [uniqueCount,collisionCount,List.map_cons,List.sum_cons] at *
    omega

/-- With 1/4≤S/q≤1/2, the simple weaker isolation margin is ≥1/8.
This exact integer inequality is sufficient for repetition. -/
theorem scaled_margin (S q : Nat) (h1 : q≤4*S) (h2 : 2*S≤q) :
    q*q≤8*S*(q-S) := by
  have h3 : q≤2*(q-S) := by omega
  calc
    q*q ≤ (4*S)*(2*(q-S)) := Nat.mul_le_mul h1 h3
    _ = ((4*S)*2)*(q-S) := by simp only [Nat.mul_assoc]
    _ = ((4*2)*S)*(q-S) := by rw [Nat.mul_right_comm 4 S 2]
    _ = 8*S*(q-S) := rfl

/-- Distinct residues in one modulus give a uniquely occupied cell. -/
theorem distinct_mod_cell {S : Nat→Prop} (p r x : Nat)
    (hx : S x) (hr : x%p=r)
    (inj : ∀ a b,S a → S b → a%p=b%p → a=b) :
    ∀ y,S y → y%p=r → y=x := by
  intro y hy h
  exact inj y x hy hx (h.trans hr.symm)

#print axioms selector_exact
#print axioms arbitrary_boundary_pind
#print axioms unique_bit_reconstruct
#print axioms unique_pointwise
#print axioms unique_mass_bound
#print axioms scaled_margin
#print axioms distinct_mod_cell
end Isolation2651
