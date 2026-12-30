import Std
namespace D2306

-- Integer-cleared local-ring combinations of zero residues.
theorem weighted_local_zero (p : Int) (cs vs : List Int)
    (h : ∀ x ∈ vs, x % p = 0) :
    ((cs.zip vs).map fun z => z.1*z.2).sum % p = 0 := by
  induction cs generalizing vs with
  | nil => simp
  | cons c cs ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      have hv := h v (by simp)
      have ht : ∀ x ∈ vs, x % p = 0 := fun x hx => h x (by simp [hx])
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [Int.add_emod, Int.mul_emod, hv, Int.mul_zero, ih vs ht]
      simp

theorem selected_generator_cover {W : Type} (Val : W → Prop) (good : W → Prop)
    (basis : List W) (hInvalid : ∀ w, ¬ Val w → ¬good w)
    (hGenerate : (∀ w ∈ basis, ¬good w) → ∀ w, ¬good w)
    (w : W) (hw : good w) : ∃ v ∈ basis, Val v := by
  classical
  apply Classical.byContradiction
  intro h
  have hquiet : ∀ v ∈ basis, ¬good v := by
    intro v hv
    exact hInvalid v (fun hV => h ⟨v,hv,hV⟩)
  exact hGenerate hquiet w hw

-- If each of two place-bases is a sound cover for its own active rows,
-- the union covers their union, even if neither basis covers all rows.
theorem union_place_cover {F W : Type} (Val : F → W → Prop)
    (P Q : F → Prop) (bs cs : List W)
    (hP : ∀ f, P f → ∃ w ∈ bs, Val f w)
    (hQ : ∀ f, Q f → ∃ w ∈ cs, Val f w)
    (f : F) (hf : P f ∨ Q f) : ∃ w ∈ bs ++ cs, Val f w := by
  rcases hf with hp | hq
  · obtain ⟨w,hm,hv⟩ := hP f hp
    exact ⟨w, List.mem_append_left _ hm,hv⟩
  · obtain ⟨w,hm,hv⟩ := hQ f hq
    exact ⟨w, List.mem_append_right _ hm,hv⟩

theorem defect_charge (n r d : Nat) (h : n ≤ r+d) : n-r ≤ d := by omega

theorem descriptor_cost_fit (n r h C : Nat) (hr : n ≤ r) (hc : r*h ≤ C) : n*h ≤ C :=
  Nat.le_trans (Nat.mul_le_mul_right h hr) hc

theorem weighted_sum_bound (xs : List Nat) (bound : Nat) (h : ∀ x ∈ xs, x ≤ bound) :
    xs.sum ≤ xs.length*bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ x ∈ xs, x ≤ bound := fun x hx => h x (by simp [hx])
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have hk := ih ht
    omega

#print axioms weighted_local_zero
#print axioms selected_generator_cover
#print axioms union_place_cover
#print axioms defect_charge
#print axioms descriptor_cost_fit
#print axioms weighted_sum_bound
end D2306
