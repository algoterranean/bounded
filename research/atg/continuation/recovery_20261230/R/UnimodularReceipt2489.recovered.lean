import Std
namespace ATG.UnimodularReceipt2489
def dot : List Nat → List Nat → Nat
  | a::as, b::bs => a*b + dot as bs
  | _, _ => 0
theorem scalar_dot_mod_zero (M c : Nat) (u v : List Nat)
    (h : ∀ b∈v, c*b%M=0) : c*dot u v%M=0 := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a us ih =>
    cases v with
    | nil => simp [dot]
    | cons b vs =>
      have hb := h b (by simp)
      have ht := ih vs (fun b hb=>h b (by simp [hb]))
      simp only [dot,Nat.mul_add]
      rw [Nat.add_mod,ht]
      have hv : c*(a*b) = a*(c*b) := by ac_rfl
      rw [hv,Nat.mul_mod,hb]
      simp
theorem unimodular_annihilator (M c : Nat) (hm : 1<M) (u v : List Nat)
    (hkernel : ∀ b∈v, c*b%M=0) (hunit : dot u v%M=1) : c%M=0 := by
  have hz := scalar_dot_mod_zero M c u v hkernel
  rw [Nat.mul_mod,hunit,Nat.mul_one,Nat.mod_mod] at hz
  exact hz
theorem verified_residue_conflict (M c : Nat) (hm : 1<M) (u v : List Nat)
    (hkernel : ∀ b∈v, c*b%M=0) (hunit : dot u v%M=1)
    (hn : c%M ≠ 0) : False := hn (unimodular_annihilator M c hm u v hkernel hunit)
#print axioms scalar_dot_mod_zero
#print axioms unimodular_annihilator
#print axioms verified_residue_conflict
end ATG.UnimodularReceipt2489
