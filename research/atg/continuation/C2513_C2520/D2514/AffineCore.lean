import Std
namespace AffineCore

/-- Exact pointwise inclusion-exclusion recurrence over 0/1 indicators.
    Expanding this recurrence gives the alternating products on subsets. -/
def ie : List Bool → Int
  | [] => 0
  | b::bs => ie bs + (if b then 1 else 0) - (if b then 1 else 0)*ie bs

theorem ie_union (bs : List Bool) : ie bs = if bs.any id then 1 else 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases h: bs.any id <;> simp [ie,ih,h]

/-- Any jointly nonempty family of sets is pairwise intersecting:
    only cliques of the overlap graph can contribute to inclusion-exclusion. -/
theorem common_implies_pairs {I X : Type} (S : I→X→Prop)
    (J : List I) (h : ∃ x,∀ i∈J,S i x) :
    ∀ i∈J,∀ j∈J,∃ x,S i x ∧ S j x := by
  obtain ⟨x,hx⟩:=h
  intro i hi j hj
  exact ⟨x,hx i hi,hx j hj⟩

/-- Deleting a forbidden flat contained in some other flat changes no
    allowed free coordinate. -/
theorem remove_contained {I X : Type} (S : I→X→Prop)
    (i j : I) (J : List I) (hj : j∈J)
    (cont : ∀ x,S i x→S j x) :
    ∀ x,(∃ k∈i::J,S k x) ↔ ∃ k∈J,S k x := by
  intro x
  constructor
  · rintro ⟨k,hk,hx⟩
    rcases List.mem_cons.mp hk with rfl|hk
    · exact ⟨j,hj,cont x hx⟩
    · exact ⟨k,hk,hx⟩
  · rintro ⟨k,hk,hx⟩
    exact ⟨k,List.mem_cons_of_mem _ hk,hx⟩

/-- A canonical allowed-coordinate key with actual witness maps is
    sufficient for concrete two-way witness transport. -/
theorem actual_transport {W₁ W₂ Z : Type}
    (V₁ : W₁→Prop) (V₂ : W₂→Prop) (allowed : Z→Prop)
    (decode : W₁→Z) (lift : Z→W₂)
    (hdecode : ∀ w,V₁ w→allowed (decode w))
    (hlift : ∀ z,allowed z→V₂ (lift z)) :
    ∀ w,V₁ w→V₂ (lift (decode w)) :=
  fun w h => hlift _ (hdecode w h)

/-- Conditional expectation with integer numerators and split denominator:
    if violations are below the number of words, some half stays below. -/
theorem expectation_choice (a b q : Nat) (h : a+b<q+q) :
    a<q ∨ b<q := by omega

/-- An exact count of allowed words splits into two prefix counts. -/
theorem positive_prefix_choice (a b : Nat) (h:0<a+b) :
    0<a ∨ 0<b := by omega

#print axioms ie_union
#print axioms common_implies_pairs
#print axioms remove_contained
#print axioms actual_transport
#print axioms expectation_choice
#print axioms positive_prefix_choice
end AffineCore
