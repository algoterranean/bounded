import Std
namespace LexOracle2611

/-- YES in the first differing answer position is preferred. -/
def Prefer (n : Nat) (x y : Nat → Bool) : Prop :=
  ∃ i, i<n ∧ (∀ j,j<i → x j=y j) ∧ x i=true ∧ y i=false

/-- Exact greedy answer selection for a deterministic adaptive oracle trace.
Certified YES is sound; when real YES occurs, a legal all-NO continuation
after that prefix remains available. No negative certificate assumption. -/
theorem greedy_actual (n : Nat) (real chosen : Nat → Bool)
    (Valid : (Nat → Bool) → Prop)
    (_chosenValid : Valid chosen)
    (optimal : ∀ v,Valid v → ¬ Prefer n v chosen)
    (yesSound : ∀ i,i<n → (∀ j,j<i → chosen j=real j) →
      chosen i=true → real i=true)
    (yesContinue : ∀ i,i<n → (∀ j,j<i → chosen j=real j) →
      real i=true →
      ∃ v,Valid v ∧ (∀ j,j<i → v j=chosen j) ∧ v i=true) :
    ∀ i,i<n → chosen i=real i := by
  have hp : ∀ k,k≤n → ∀ j,j<k → chosen j=real j := by
    intro k
    induction k with
    | zero => intro hk j hj; omega
    | succ k ih =>
      intro hk j hj
      have hkn : k<n := by omega
      have hprev := ih (by omega)
      by_cases hjk : j<k
      · exact hprev j hjk
      · have he : j=k := by omega
        subst j
        cases hc : chosen k
        · cases hr : real k
          · rfl
          · obtain ⟨v,hv,hvp,hvi⟩ := yesContinue k hkn hprev hr
            exfalso
            exact optimal v hv ⟨k,hkn,hvp,hvi,hc⟩
        · have hr := yesSound k hkn hprev hc
          exact hr.symm
  intro i hi
  exact hp (i+1) (by omega) i (by omega)

/-- A fixed-width lower payload cannot reverse high-field ordering. -/
theorem high_field_order (a b lowA lowB width : Nat)
    (hab : a<b) (ha : lowA<width) :
    a*width+lowA < b*width+lowB := by
  calc
    a*width+lowA < a*width+width := Nat.add_lt_add_left ha _
    _ = (a+1)*width := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ b*width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hab)
    _ ≤ b*width+lowB := Nat.le_add_right _ _

/-- At the first differing answer bit, complemented YES is zero.
Any remaining suffix fields preserve that strict preference. -/
theorem complemented_yes_preferred (prefixTail width tailYes tailNo : Nat)
    (hyes : tailYes<width) :
    (prefixTail*2)*width+tailYes <
      (prefixTail*2+1)*width+tailNo :=
  high_field_order _ _ _ _ _ (by omega) hyes

/-- All earlier rows have an actual positive certificate. If the next
prefix lacks one, its last row has no positive certificate. -/
theorem hard_row_from_prefix (n : Nat) (P : Nat → Type)
    (prefixWitness : ∀ i,i<n → Nonempty (P i))
    (noNext : ¬ ∀ i,i<n+1 → Nonempty (P i)) :
    ¬ Nonempty (P n) := by
  intro hn
  apply noNext
  intro i hi
  by_cases h : i<n
  · exact prefixWitness i h
  · have he : i=n := by omega
    subst i
    exact hn

/-- A finite menu of checked hard candidates may be replaced by one
actual successful selected candidate. No assumption of efficient hardness recognition
is encoded; this is merely the exact selection condition. -/
theorem menu_collapse {α : Type} (Bad : α → Prop) (menu : List α)
    (selected : α) (selector : (∃ x ∈ menu,Bad x) → Bad selected)
    (h : ¬ Bad selected) : ∀ x ∈ menu,¬ Bad x := by
  intro x hx hb
  exact h (selector ⟨x,hx,hb⟩)

#print axioms greedy_actual
#print axioms high_field_order
#print axioms complemented_yes_preferred
#print axioms hard_row_from_prefix
#print axioms menu_collapse
end LexOracle2611
