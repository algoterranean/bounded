import Std
namespace Constructive3437
/-- A graph witness implies soundness of a certificate even when
the graph is not declared as a new function symbol. -/
theorem graph_sound {X F W A : Type} {R : X → F → W → Prop}
    {Bad : F → A → Prop}
    (h : ∀ x f v a, R x f v → ¬ Bad f a)
    {f : F} (cert : ∃ x v, R x f v) :
    ∀ a, ¬ Bad f a := by
  obtain ⟨x,v,hv⟩ := cert
  intro a; exact h x f v a hv

/-- For every feasible threshold, a sound graph produces an unbounded
set of certified formulas. -/
theorem graph_unbounded {F W : Type} {R : Nat → F → W → Prop}
    {len : F → Nat}
    (ht : ∀ n, ∃ f v, R n f v)
    (hb : ∀ n f v, R n f v → n ≤ len f) :
    ∀ n, ∃ f, n ≤ len f ∧ ∃ m v, R m f v := by
  intro n
  obtain ⟨f,v,h⟩ := ht n
  exact ⟨f,hb n f v h,n,v,h⟩

/-- Generic finite-candidate choice is constructive once an actual
open validator and successful list element are supplied. -/
theorem first_valid {A : Type} (p : A → Bool) :
    ∀ xs : List A, (∃ x, x ∈ xs ∧ p x = true) →
    ∃ y, xs.find? p = some y ∧ p y = true := by
  intro xs
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro h
    by_cases hpa : p a = true
    · exact ⟨a,by simp [List.find?,hpa],hpa⟩
    · have hpb : p a = false := by cases he : p a <;> simp_all
      obtain ⟨x,hx,hpx⟩ := h
      have hxa : x ∈ as := by
        have hh := List.mem_cons.mp hx
        rcases hh with xx | ha
        · subst x; simp [hpb] at hpx
        · exact ha
      obtain ⟨y,hy,hpy⟩ := ih ⟨x,hxa,hpx⟩
      exact ⟨y,by simp [List.find?,hpb,hy],hpy⟩

/-- Only submitted Val is needed for a single query. -/
theorem signed_choice {F W : Type} (Val : F → W → Bool) (f : F) (w : W) :
    (∃ a, Val f a = true) ∨ Val f w = false := by
  cases h : Val f w with
  | false => exact Or.inr rfl
  | true => exact Or.inl ⟨w,h⟩

/-- One-round witnessing defeats the exhibited counterexample sentence
when the actual finite self-code construction yields a Q receipt. -/
theorem no_winning_refuter {E D F W Z : Type}
    (Legal : E → D → Prop) (Q : E → D → F → W → Z → Prop)
    (f : E → D → F) (w : E → D → W)
    (counter : ∃ e d z, Legal e d ∧ Q e d (f e d) (w e d) z) :
    ¬ ∀ e d, Legal e d → ∀ z, ¬ Q e d (f e d) (w e d) z := by
  intro win
  obtain ⟨e,d,z,hl,hq⟩ := counter
  exact win e d hl z hq

#print axioms graph_sound
#print axioms graph_unbounded
#print axioms first_valid
#print axioms signed_choice
#print axioms no_winning_refuter
end Constructive3437
