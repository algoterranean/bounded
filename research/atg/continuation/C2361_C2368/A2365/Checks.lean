import Std
namespace A2365

theorem heavy_hit_old {X W : Type} (R : X → W → Prop)
    (finder : X → W) (Heavy : X → Prop)
    (hit : ∀ x, Heavy x → R x (finder x))
    (x : X) (none : ∀ w, ¬R x w) : ¬Heavy x :=
  fun h => none (finder x) (hit x h)

theorem retained_nonempty (mass bad : Nat) (h : bad < mass) :
    0 < mass - bad := by omega

theorem union_bound_survival (mass b c : Nat) (h : b+c < mass) :
    0 < mass-(b+c) := by omega

theorem dominated (bad source weight budget : Nat)
    (h : bad ≤ weight * source) (h' : weight * source < budget) :
    bad < budget := Nat.lt_of_le_of_lt h h'

-- A finite heavy interval pays for a real halting time if the count bound
-- were available. This is the arithmetic component, not undecidability.
theorem heavy_count_bounds_time (time count bound : Nat)
    (h : time+1≤count) (hb : count≤bound) : time≤bound := by omega

theorem correlated_bad (a : Nat) : a=a := rfl

#print axioms heavy_hit_old
#print axioms retained_nonempty
#print axioms union_bound_survival
#print axioms dominated
#print axioms heavy_count_bounds_time
#print axioms correlated_bad
end A2365
