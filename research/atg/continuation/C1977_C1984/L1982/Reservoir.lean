import Std

theorem finiteStretch (n j J : Nat) (hn : 1 < n) (h : j < J) :
    n^j < n^J := by
  exact Nat.pow_lt_pow_right hn h

theorem rootClosure (A B : Type) (G : A → B)
    (root : B → A) (hroot : ∀ y, G (root y)=y) :
    ∀ y, ∃ x, G x=y :=
  fun y => ⟨root y,hroot y⟩

theorem composeDecoded (A B C : Type) (D : A → B) (E : B → C)
    (surD : ∀ y, ∃ x, D x=y) (surE : ∀ z, ∃ y, E y=z) :
    ∀ z, ∃ x, E (D x)=z := by
  intro z
  obtain ⟨y,hy⟩ := surE z
  obtain ⟨x,hx⟩ := surD y
  exact ⟨x,by rw [hx,hy]⟩

theorem missingContradiction (A B : Type) (G : A → B) (target : B)
    (h : ∀ x, G x ≠ target) (sur : ∀ y, ∃ x, G x=y) : False := by
  obtain ⟨x,hx⟩ := sur target
  exact h x hx

theorem packedLength (n k ell : Nat) (h : k*n≤ell) : n*k≤ell := by
  simpa [Nat.mul_comm] using h

#print axioms finiteStretch
#print axioms rootClosure
#print axioms composeDecoded
#print axioms missingContradiction
#print axioms packedLength
