import Std
namespace ATG.G2332

theorem slice_nonzero (a b : Int) (h : a-b≠0) :
    a≠0 ∨ b≠0 := by omega

theorem constant_cancel (a b c : Int) : (a+c)-(b+c)=a-b := by omega

theorem density_multiply (n s q Q : Nat) (h : n≤s*Q) :
    q*n≤s*(q*Q) := by
  calc
    q*n ≤ q*(s*Q) := Nat.mul_le_mul_left q h
    _ = s*(q*Q) := by ac_rfl

theorem weighted_domination (s Q Q' n : Nat) (h : n≤s*Q)
    (hh : Q≤Q') : n≤s*Q' :=
  Nat.le_trans h (Nat.mul_le_mul_left s hh)

theorem binary_budget (a b : Nat) (h : a≤b) :
    2^a≤2^b := Nat.pow_le_pow_right (by decide) h

theorem amplification_cover {X : Type} (Good : X → Prop)
    (seed : List X) (h : ∃ x, x ∈ seed ∧ Good x) : ∃ x, Good x := by
  obtain ⟨x,_,hx⟩ := h
  exact ⟨x,hx⟩

#print axioms slice_nonzero
#print axioms constant_cancel
#print axioms density_multiply
#print axioms weighted_domination
#print axioms binary_budget
#print axioms amplification_cover
end ATG.G2332
