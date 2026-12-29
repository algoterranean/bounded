import Std
namespace ATG.G2364
theorem hit_threshold (mu estimate tau : Int)
    (err : mu-estimate≤tau) (h : 2*tau≤mu) :
    tau≤estimate := by omega

theorem paid_projection_sound {X T : Type} (Val : T → Prop)
    (proj : T → X) (Member : X → Prop)
    (sound : ∀ t, Val t → Member (proj t))
    (t : T) (h : Val t) : Member (proj t) := sound t h

theorem distinct_tag {X N : Type} (tag : X → N)
    (x y : X) (n m : N) (hx : tag x = n) (hy : tag y = m)
    (h : n ≠ m) : x ≠ y := by
  intro he
  exact h (hx.symm.trans (he ▸ hy))

theorem pair_bound (p total : Nat) (h : p≤total) :
    p*p≤p*total := Nat.mul_le_mul_left p h

theorem same_param_transport {A F W : Type} (g : A → F)
    (h : A → W) (Val : F → W → Prop) (a : A)
    (hit : Val (g a) (h a)) : ∃ w, Val (g a) w := ⟨h a,hit⟩

theorem threshold_count (a b c : Nat) (h : a≤b) (hb : b≤c) :
    a≤c := Nat.le_trans h hb

#print axioms hit_threshold
#print axioms paid_projection_sound
#print axioms distinct_tag
#print axioms pair_bound
#print axioms same_param_transport
#print axioms threshold_count
end ATG.G2364
