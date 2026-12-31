import Boundary3517

namespace R3525
open R3517

def Prefix (p : Nat → Prop) (z : Nat) : Prop := ∃ x, x<z ∧ p x

theorem prefix_adjacent_absent (p : Nat → Prop) (z : Nat) (h : ¬p z) :
    Prefix p z ↔ Prefix p (z+1) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨x,by omega,hp⟩
  · rintro ⟨x,hx,hp⟩
    have hne : x ≠ z := by
      intro he
      exact h (he ▸ hp)
    exact ⟨x,by omega,hp⟩

/-- Boolean labels disagree on equivalent adjacent prefix questions. -/
theorem one_wrong (p : Nat → Prop) (f : Nat → Bool) (z : Nat)
    (hz : ¬p z) (h0 : f z = false) (h1 : f (z+1) = true) :
    (Prefix p z ∧ f z = false) ∨ (¬Prefix p (z+1) ∧ f (z+1) = true) := by
  classical
  by_cases h : Prefix p z
  · exact Or.inl ⟨h,h0⟩
  · exact Or.inr ⟨fun hw => h ((prefix_adjacent_absent p z hz).2 hw),h1⟩

/-- A subset closed under the actual boundary algorithm cannot omit an
ambient witness if the stored query circuit answers all subset prefixes
correctly. No initial-segment premise. -/
theorem local_prefix_closure (A : Nat → Prop) (p : Nat → Prop)
    (f : Nat → Bool) (u : Nat)
    (hzero : A 0) (hend : A (u+1))
    (hclosed : A (boundary f 0 (u+1)))
    (hsucc : ∀ x, A x → A (x+1))
    (hcorrect : ∀ x, A x → x≤u+1 → (f x = true ↔ Prefix p x))
    (hw : ∃ x, x≤u ∧ p x) :
    ∃ x, A x ∧ x≤u ∧ p x := by
  have h0 : f 0 = false := by
    cases h : f 0 <;> simp_all [Prefix]
  have h1 : f (u+1) = true := by
    apply (hcorrect _ hend (Nat.le_refl _)).2
    obtain ⟨x,hx,hp⟩ := hw
    exact ⟨x,by omega,hp⟩
  let z := boundary f 0 (u+1)
  have hb := boundary_exact f 0 (u+1) (by omega) h0 h1
  change 0≤z ∧ z+1≤u+1 ∧ f z=false ∧ f (z+1)=true at hb
  have hno : ¬ Prefix p z := by
    intro h
    have htrue := (hcorrect z hclosed (by omega)).2 h
    have hf := hb.2.2.1
    simp_all
  obtain ⟨x,hx,hp⟩ := (hcorrect (z+1) (hsucc z hclosed) hb.2.1).1 hb.2.2.2
  have heq : x=z := by
    by_cases h : x=z
    · exact h
    · exact False.elim (hno ⟨x,by omega,hp⟩)
  subst x
  exact ⟨z,hclosed,by omega,hp⟩

/-- Constructive logical part of the two-query refuter: if all admissible
numbers omit p, but the endpoint bits are 0,1, the computed adjacent pair
is equivalent and has opposite labels. -/
theorem omitted_boundary_pair (A : Nat → Prop) (p : Nat → Prop)
    (f : Nat → Bool) (u : Nat)
    (hclosed : A (boundary f 0 (u+1)))
    (hmiss : ∀ x, A x → ¬p x)
    (h0 : f 0 = false) (h1 : f (u+1) = true) :
    let z := boundary f 0 (u+1)
    z≤u ∧ (Prefix p z ↔ Prefix p (z+1)) ∧
      f z=false ∧ f (z+1)=true := by
  let z := boundary f 0 (u+1)
  have hb := boundary_exact f 0 (u+1) (by omega) h0 h1
  change 0≤z ∧ z+1≤u+1 ∧ f z=false ∧ f (z+1)=true at hb
  exact ⟨by omega,prefix_adjacent_absent p z (hmiss z hclosed),hb.2.2⟩

/-- Exact endpoint and pair classification. No method for selecting the
wrong member's label in the equivalent-pair branch is asserted. -/
theorem endpoint_or_pair (A : Nat → Prop) (p : Nat → Prop)
    (f : Nat → Bool) (u : Nat)
    (hw : ∃ x, x≤u ∧ p x)
    (hclosed : A (boundary f 0 (u+1)))
    (hmiss : ∀ x, A x → ¬p x) :
    (f 0 = true ∧ ¬Prefix p 0) ∨
    (f (u+1) = false ∧ Prefix p (u+1)) ∨
    (∃ z≤u, (Prefix p z ↔ Prefix p (z+1)) ∧
      f z=false ∧ f (z+1)=true) := by
  cases h0 : f 0
  · cases h1 : f (u+1)
    · right; left
      obtain ⟨x,hx,hp⟩ := hw
      exact ⟨rfl, x, by omega, hp⟩
    · right; right
      exact ⟨_, omitted_boundary_pair A p f u hclosed hmiss h0 h1⟩
  · left
    exact ⟨rfl, by simp [Prefix]⟩

#print axioms prefix_adjacent_absent
#print axioms one_wrong
#print axioms local_prefix_closure
#print axioms omitted_boundary_pair
#print axioms endpoint_or_pair
end R3525
