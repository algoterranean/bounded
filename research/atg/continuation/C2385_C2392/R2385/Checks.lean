import Std
namespace R2385

theorem and_gate (a b z : Bool) :
    ((a || !z) && (b || !z) && (!a || !b || z)) = true ↔ z = (a && b) := by decide +revert

theorem or_gate (a b z : Bool) :
    ((!a || z) && (!b || z) && (a || b || !z)) = true ↔ z = (a || b) := by decide +revert

theorem guarded_copy (g a b : Bool) :
    ((!g || !a || b) && (!g || a || !b)) = true ↔ (g = true → a = b) := by decide +revert

theorem guarded_outside_write (g h a b : Bool) :
    ((!g || h || !a || b) && (!g || h || a || !b)) = true ↔
      (g = true → h = false → a = b) := by decide +revert

theorem split_clause (g h a b u : Bool) (hu : u = (!g || h)) :
    (u || a || b) = (!g || h || a || b) := by subst u; rfl

theorem onehot_unique {I : Type} (v : I → Bool)
    (h : ∀ i j, i ≠ j → v i = false ∨ v j = false)
    (i j : I) (hi : v i = true) (hj : v j = true) : i = j := by
  classical
  by_cases hn : i = j
  · exact hn
  · obtain ha | hb := h i j hn <;> simp_all

theorem prefix_or (v : Nat → Bool) (p : Nat → Bool) (h0 : p 0 = false)
    (hs : ∀ i, p (i+1) = (p i || v i)) (k : Nat) :
    p k = true ↔ ∃ j, j < k ∧ v j = true := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j,hj,hv⟩ | hv)
      · exact ⟨j,by omega,hv⟩
      · exact ⟨k,by omega,hv⟩
    · rintro ⟨j,hj,hv⟩
      by_cases h : j=k
      · exact Or.inr (h ▸ hv)
      · exact Or.inl ⟨j,by omega,hv⟩

theorem pad_arithmetic (r : Nat) (hr : 77 ≤ r) :
  ∃ a b : Nat, b < 8 ∧ r = 8*a+11*b := by
  let b := (3*r)%8
  have hb : b<8 := Nat.mod_lt _ (by decide)
  have hm : r%8=(11*b)%8 := by dsimp [b];omega
  refine ⟨(r-11*b)/8,b,hb,?_⟩
  omega

theorem block_budget (V l : Nat) (h : l ≤ 3*(V+3)+2) :
    77 ≤ 3*(V+3)+80-l := by omega

#print axioms and_gate
#print axioms or_gate
#print axioms guarded_copy
#print axioms guarded_outside_write
#print axioms split_clause
#print axioms onehot_unique
#print axioms prefix_or
#print axioms pad_arithmetic
#print axioms block_budget
end R2385
