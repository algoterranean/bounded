import Lean

theorem slice_compose {P H W : Type} (U : P → H → Prop)
    (A : P → Prop) (V : P → W → Prop) (menu : P → List W)
    (late : ∀ p h, U p h → A p)
    (early : ∀ p, A p → ∃ w ∈ menu p, V p w)
    (p : P) (h : H) (hu : U p h) :
    ∃ w ∈ menu p, V p w :=
  early p (late p h hu)

theorem decoded_slice {P H W C : Type} (U : P → H → Prop)
    (B : P → C → Prop) (V : P → W → Prop)
    (menu : P → List C) (decode : P → C → W)
    (early : ∀ p, ∃ c ∈ menu p, B p c)
    (late : ∀ p h c, U p h → B p c → V p (decode p c))
    (p : P) (h : H) (hu : U p h) :
    ∃ c ∈ menu p, V p (decode p c) := by
  obtain ⟨c, hc, hb⟩ := early p
  exact ⟨c, hc, late p h c hu hb⟩

theorem no_first_upgrade {P H W : Type} (U : P → H → Prop)
    (V : P → W → Prop) (menu : P → List W)
    (cover : ∀ p h, U p h → ∃ w ∈ menu p, V p w)
    (p : P) (h : H) (hn : ∀ w ∈ menu p, ¬V p w) :
    ¬ U p h := by
  intro hu
  obtain ⟨w, hw, hv⟩ := cover p h hu
  exact hn w hw hv

theorem exact_target_transport {K W : Type} (V : K → W → Prop)
    (F G : K) (h : F = G) (w : W) (hv : V G w) : V F w := by
  simpa [h] using hv

theorem earliest_upgrade (N : Nat) (bad : Nat → Prop)
    (h : ∃ i, i < N ∧ bad i)
    (cover : ∀ i, i < N → bad i → (∀ j, j < i → ¬ bad j) → False) :
    False := by
  classical
  obtain ⟨i, hi, hb⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hek : ∃ j, j < i ∧ bad j
    · obtain ⟨j, hj, hb'⟩ := hek
      exact ih j hj (Nat.lt_trans hj hi) hb'
    · exact cover i hi hb (by intro j hj hb'; exact hek ⟨j,hj,hb'⟩)

#print axioms slice_compose
#print axioms decoded_slice
#print axioms no_first_upgrade
#print axioms exact_target_transport
#print axioms earliest_upgrade
