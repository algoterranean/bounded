import Std

namespace Census2695

/-- Menu safety: fixed recipe h with physically polynomial exterior bounds,
arbitrary challenged F and arbitrary certificate. This kernel abstracts only
the eventual cutoff, not an unproved hard-search premise. -/
def menuSafe (R : Nat → List Bool → List Bool → Prop)
    (Val : List Bool → List Bool → Prop)
    (h : Nat → Nat → List Bool) (aCap : Nat → Nat) : Prop :=
  ∃ T, ∀ n ≥ T, ∀ a ≤ aCap n, ∀ F c, R n F c → ¬ Val F (h n a)

/-- Reparameterize a receipt to any larger physically paid unary seed. -/
def liftedR (R : Nat → List Bool → List Bool → Prop)
    (m : Nat) (F : List Bool) (c : Nat × List Bool) : Prop :=
  m ≤ c.1 ∧ R c.1 F c.2

/-- Larger-seed transfer needs menu safety over the inverse seed and advice.
There is no computable inverse selection or fixed exponent assumption. -/
theorem seed_receipt_safety
    (R : Nat → List Bool → List Bool → Prop)
    (Val : List Bool → List Bool → Prop)
    (h : Nat → Nat → List Bool) (aCap : Nat → Nat)
    (safe : ∃ T, ∀ n ≥ T, ∀ m ≤ n, ∀ a ≤ aCap m, ∀ F c,
      R n F c → ¬ Val F (h m a)) :
    ∃ T, ∀ m ≥ T, ∀ a ≤ aCap m, ∀ F c,
      liftedR R m F c → ¬ Val F (h m a) := by
  obtain ⟨T,hs⟩ := safe
  refine ⟨T,?_⟩
  intro m hm a ha F c hc
  have hn : m ≤ c.1 := hc.1
  exact hs c.1 (by omega) m hn a ha F c.2 hc.2

/-- Abstract literal rows and occurrence masks. Matching a subroster to a
census does not manufacture a negative receipt for a different formula. -/
def rowAt (rows : List (List Bool)) (i : Fin rows.length) : List Bool := rows[i]

theorem marked_match_transfer
    (C : List (List Bool)) (M : Fin C.length → Bool)
    (Val : List Bool → List Bool → Prop)
    (W : Fin C.length → List Bool)
    (valid : ∀ i, M i = true → Val (rowAt C i) (W i))
    (safe : ∀ i, M i = false → ∀ w, ¬ Val (rowAt C i) w)
    (F : List Bool) (i : Fin C.length) (hi : rowAt C i = F) :
    (M i = true → Val F (W i)) ∧ (M i = false → ∀ w, ¬ Val F w) := by
  constructor
  · intro hm; rw [← hi]; exact valid i hm
  · intro hm w; rw [← hi]; exact safe i hm w

theorem duplicate_mask_coherence
    (C : List (List Bool)) (M : Fin C.length → Bool)
    (Val : List Bool → List Bool → Prop)
    (W : Fin C.length → List Bool)
    (valid : ∀ i, M i = true → Val (rowAt C i) (W i))
    (safe : ∀ i, M i = false → ∀ w, ¬ Val (rowAt C i) w)
    (i j : Fin C.length) (same : rowAt C i = rowAt C j) : M i = M j := by
  cases hi : M i <;> cases hj : M j
  · rfl
  · have hv := valid j hj
    rw [← same] at hv
    exact False.elim (safe i hi (W j) hv)
  · have hv := valid i hi
    rw [same] at hv
    exact False.elim (safe j hj (W i) hv)
  · rfl

/-- Every pointwise recipe output appears in the one sufficiently large
bounded census by the actual compiler and clock inclusion hypothesis. -/
theorem subroster_all_matches
    (C F : List (List Bool))
    (coverage : ∀ f ∈ F, ∃ i : Fin C.length, rowAt C i = f) :
    ∀ j : Fin F.length, ∃ i : Fin C.length, rowAt C i = rowAt F j := by
  intro j
  apply coverage
  exact List.getElem_mem j.isLt

theorem represented_boundary
    (l : Nat) (P : Nat → Bool) (h0 : P 0 = true) (hl : P l = false) :
    ∃ i < l, P i = true ∧ P (i+1) = false := by
  induction l with
  | zero => simp_all
  | succ n ih =>
    cases h : P n with
    | false =>
      obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i,by omega,ha,hb⟩
    | true => exact ⟨n,by omega,h,hl⟩

/-- Simple polynomial source bounds at each exterior clock N. -/
theorem census_count_bound (N programs seeds advice : Nat)
    (hp : programs ≤ 2*(N+2)) (hs : seeds ≤ N+1) (ha : advice ≤ N+1) :
    programs*seeds*advice ≤ (2*(N+2))*(N+1)*(N+1) :=
  Nat.mul_le_mul (Nat.mul_le_mul hp hs) ha

#print axioms seed_receipt_safety
#print axioms marked_match_transfer
#print axioms duplicate_mask_coherence
#print axioms subroster_all_matches
#print axioms represented_boundary
#print axioms census_count_bound
end Census2695

namespace Census2695
/-- Reparameterizing through one fixed ordinary invertible scale needs only
ordinary unary eventual safety for the composed inverse recipe. -/
theorem fixed_scale_safety
    (R : Nat → List Bool → List Bool → Prop)
    (Val : List Bool → List Bool → Prop)
    (g inv : Nat→Nat) (grow : ∀ m, m ≤ g m)
    (inverse : ∀ m, inv (g m) = m)
    (h : Nat→List Bool)
    (safe : ∃ T, ∀ N ≥ T, ∀ F c, R N F c → ¬ Val F (h (inv N))) :
    ∃ T, ∀ m ≥ T, ∀ F c, R (g m) F c → ¬ Val F (h m) := by
  obtain ⟨T,hs⟩ := safe
  refine ⟨T,?_⟩
  intro m hm F c hr hv
  have hn := Nat.le_trans hm (grow m)
  have hc := hs (g m) hn F c hr
  rw [inverse] at hc
  exact hc hv

/-- A fixed source-specialized receipt can use a checked occurrence lift
through the actual larger residual. No arbitrary receipt-controlled decoder. -/
theorem specialized_transport_safe
    (R : Nat → List Bool → List Bool → Prop)
    (Val : List Bool → List Bool → Prop)
    (large cert : Nat→List Bool)
    (lift h : Nat→List Bool → List Bool)
    (recipe : Nat→List Bool)
    (S : Nat → List Bool → Prop)
    (transport : ∀ m f w, S m f → Val f w →
        R m (large m) (cert m) ∧ Val (large m) (lift m w))
    (safe : ∃ T, ∀ m ≥ T, ∀ F c,
      R m F c → ¬ Val F (h m (recipe m)))
    (agree : ∀ m, lift m (recipe m) = h m (recipe m)) :
    ∃ T, ∀ m ≥ T, ∀ f, S m f → ¬ Val f (recipe m) := by
  obtain ⟨T,hs⟩ := safe
  refine ⟨T,?_⟩
  intro m hm f hf hv
  obtain ⟨hR,hV⟩ := transport m f (recipe m) hf hv
  rw [agree] at hV
  exact hs m hm (large m) (cert m) hR hV

#print axioms fixed_scale_safety
#print axioms specialized_transport_safe
end Census2695
