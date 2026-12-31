import Std
namespace G3292
theorem combine_witness {L R W : Type} (localP : L → Prop) (outside : R → Prop)
    (full : W → Prop) (glue : ∀ l r, localP l → outside r → ∃ w, full w)
    (outsideWitness : ∃ r, outside r) (negative : ∀ w, ¬full w) :
    ∀ l, ¬localP l := by
  intro l hl
  obtain ⟨r,hr⟩ := outsideWitness
  obtain ⟨w,hw⟩ := glue l r hl hr
  exact negative w hw

theorem certified_threshold (n d m : Nat) (Full : Prop)
    (base : d≤n) (lift : d≤n-m → Full) (negative : ¬Full) :
    n-d+1≤m := by
  have hn : ¬d≤n-m := fun h => negative (lift h)
  omega

theorem bounded_local_excess (n d m δ : Nat)
    (base : d≤n) (inside : m≤n)
    (no : n-d+1≤m) (deficit : d-(n-m)≤δ) :
    m-(n-d+1)<δ := by omega

theorem disjoint_matching {A B : Type} (p : A → B) (q : A → B)
    (S T : A → Prop)
    (hp : ∀ x y, S x → S y → p x=p y → x=y)
    (hq : ∀ x y, T x → T y → q x=q y → x=y)
    (separate : ∀ x y, S x → T y → p x≠q y)
    (both : ∀ x, ¬(S x ∧ T x)) [DecidablePred S] :
    ∀ x y, (S x∨T x) → (S y∨T y) →
      (if S x then p x else q x)=(if S y then p y else q y) → x=y := by
  intro x y hx hy
  rcases hx with hs|ht <;> rcases hy with hs'|ht'
  · simp only [if_pos hs,if_pos hs'];exact hp x y hs hs'
  · have nn : ¬S y := fun h=>both y ⟨h,ht'⟩
    simp only [if_pos hs,if_neg nn];intro h;exact False.elim (separate x y hs ht' h)
  · have nn : ¬S x := fun h=>both x ⟨h,ht⟩
    simp only [if_neg nn,if_pos hs'];intro h;exact False.elim (separate y x hs' ht h.symm)
  · have nn : ¬S x := fun h=>both x ⟨h,ht⟩
    have nn' : ¬S y := fun h=>both y ⟨h,ht'⟩
    simp only [if_neg nn,if_neg nn'];exact hq x y ht ht'

theorem augment_missing {B : Type} (present : B → Prop) (feasible : Nat → Prop)
    (k : Nat) (maximum : ¬feasible (k+1)) (y : B)
    (augment : present y → feasible (k+1)) : ¬present y :=
  fun hy => maximum (augment hy)

#print axioms combine_witness
#print axioms certified_threshold
#print axioms bounded_local_excess
#print axioms disjoint_matching
#print axioms augment_missing
end G3292
