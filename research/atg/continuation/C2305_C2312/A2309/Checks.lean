import Std
namespace A2309
def lift (s : Nat → Bool) (period i : Nat) : Bool := s (i % period)

theorem seed_equal_at_period (s : Nat → Bool) (p i : Nat) :
    lift s p (i+p) = lift s p i := by
  simp [lift]

theorem no_marker_period (s : Nat → Bool) (p q : Nat)
    (hp : 0 < p) (hpq : p ≤ q)
    (hz : ∀ i < q, lift s p i = false)
    (ho : lift s p q = true) : False := by
  have hlt : q-p < q := by omega
  have hh := hz (q-p) hlt
  have he : q-p+p=q := by omega
  have heq := seed_equal_at_period s p (q-p)
  rw [he] at heq
  rw [ho,hh] at heq
  contradiction

theorem constant_seed_pos (i : Nat) (b : Bool) :
    lift (fun _ => b) 1 i = b := by rfl

theorem paid_fit (r q b M : Nat)
    (h : r*(q+1)*(2*b+2) ≤ M) : r*(2*b+2) ≤ M := by
  have h0 : r ≤ r*(q+1) := Nat.le_mul_of_pos_right r (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h0) h

theorem actual_hit_reply (activated good yes : Prop)
    (h : activated → good) (h1 : good → yes) (ha : activated) : yes :=
  h1 (h ha)

#print axioms seed_equal_at_period
#print axioms no_marker_period
#print axioms constant_seed_pos
#print axioms paid_fit
#print axioms actual_hit_reply
end A2309
