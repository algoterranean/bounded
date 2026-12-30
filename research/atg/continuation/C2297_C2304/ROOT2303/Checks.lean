import Std
namespace Root2303

theorem fresh_witness {F W : Type} (Val : F → W → Prop)
    (ws : List W) (f : F) (w : W)
    (miss : ∀ v, v ∈ ws → ¬ Val f v) (hit : Val f w) :
    w ∉ ws := fun hw => miss w hw hit

theorem lower_triangular_step {F W : Type} (Val : F → W → Prop)
    (ws : List W) (f : F) (w : W)
    (miss : ∀ v, v ∈ ws → ¬ Val f v) (hit : Val f w) :
    Val f w ∧ ∀ v, v ∈ ws → ¬ Val f v := ⟨hit,miss⟩

theorem canonical_lower {F K W V : Type} (Kof : F → K) (VF : F → W → Prop)
    (VK : K → V → Prop) (lift : F → V → W)
    (good : ∀ f v, VK (Kof f) v → VF f (lift f v))
    (f : F) (v : V) (miss : ¬ VF f (lift f v)) : ¬ VK (Kof f) v :=
  fun h => miss (good f v h)

theorem max_diff_cancels {X : Type} (a b : Nat → X) (i j : Nat)
    (h : ∀ k, i < k → a k = b k) (ij : i < j) : a j = b j := h j ij

def errsum : List Int → Int
  | [] => 0
  | x :: xs => x + errsum xs
theorem sum_error_bound (xs : List Int) (e : Int)
    (hb : ∀ x, x ∈ xs → -e ≤ x ∧ x ≤ e) :
    -((Int.ofNat xs.length)*e) ≤ errsum xs ∧
      errsum xs ≤ (Int.ofNat xs.length)*e := by
  induction xs with
  | nil => simp [errsum]
  | cons x xs ih =>
    have hx := hb x (List.mem_cons_self)
    have hxs := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
    have hl : Int.ofNat (xs.length+1) = Int.ofNat xs.length+1 := by rfl
    simp only [errsum, List.length_cons]
    rw [hl, Int.add_mul, Int.one_mul]
    omega

theorem half_phase_gap_scaled (q e : Int) (he : 8*e ≤ q) :
    3*q ≤ 8*(q/2-e)+4 := by omega

theorem packing_cell_gap (distance cell : Nat) (same_cell : distance ≤ cell)
    (sep : cell < distance) : False := by omega

theorem largest_diff_nonzero {I : Type} (v w : I → Int) (i : I)
    (sep : 0 < v i - w i) : v ≠ w := by
  intro he
  rw [he] at sep
  omega

#print axioms fresh_witness
#print axioms lower_triangular_step
#print axioms canonical_lower
#print axioms max_diff_cancels
#print axioms sum_error_bound
#print axioms half_phase_gap_scaled
#print axioms packing_cell_gap
#print axioms largest_diff_nonzero
end Root2303
