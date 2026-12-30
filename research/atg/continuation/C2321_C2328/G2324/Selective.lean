import Std
namespace ATG.G2324

theorem early_recovery {F W Z : Type} (Val : F → W → Prop)
    (target : F) (T : Z → F × W)
    (g : Z → Prop) (defg : ∀ z, g z ↔ (T z).1 = target ∧ Val target (T z).2)
    (hit : ∃ z, g z) : ∃ w, Val target w := by
  obtain ⟨z,hz⟩ := hit
  exact ⟨(T z).2, ((defg z).mp hz).2⟩

theorem no_late_upgrade {Z : Type} (g : Z → Prop)
    (sample : Z → Prop)
    (hitting : (∃ z, g z) → ∃ z, sample z ∧ g z)
    (missing : ∀ z, sample z → ¬g z) : ¬∃ z, g z := by
  intro h
  obtain ⟨z,hs,hg⟩ := hitting h
  exact missing z hs hg

theorem moebius_step (target sumOthers : Int)
    (zeroEval : target + sumOthers = 0) (zeroOthers : sumOthers = 0) :
    target = 0 := by omega

theorem product_ball_paid (a b c d : Nat) (h1 : a≤c) (h2 : b≤d) :
    a*b≤c*d := Nat.mul_le_mul h1 h2

theorem split_nonzero (a b : Int) (h : b ≠ 0) :
    a ≠ 0 ∨ a+b ≠ 0 := by omega

theorem low_weight_not_all_ones (m w : Nat) (h : w<m) : w≠m := by omega

#print axioms early_recovery
#print axioms no_late_upgrade
#print axioms moebius_step
#print axioms product_ball_paid
#print axioms split_nonzero
#print axioms low_weight_not_all_ones
end ATG.G2324
