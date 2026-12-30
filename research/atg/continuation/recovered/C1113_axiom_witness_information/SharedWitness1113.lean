import Lean
namespace SharedWitness1113

/-- Replacing a monomial containing a heavy block by its complementary
block times a degree-d polynomial strictly decreases total degree. -/
theorem complement_decreases (total block selected d : Nat)
    (hsel : selected ≤ block) (htot : selected ≤ total)
    (heavy : block+d < 2*selected) :
    (total-selected)+(block-selected)+d < total := by omega

theorem degree_bound_of_nonheavy (block selected d : Nat)
    (h : ¬ block + d < 2*selected) :
    selected ≤ (block+d)/2 := by omega

/-- Abstract cardinality accounting of independent sets of accessible instances. -/
def prod : List Nat → Nat
  | [] => 1
  | x::xs => x * prod xs

theorem prod_bound (pairs : List (Nat × Nat))
    (h : ∀ f ∈ pairs, f.1 ≤ f.2) :
    prod (pairs.map Prod.fst) ≤ prod (pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [prod]
  | cons f fs ih =>
    have hxy := h f (by simp)
    have ht : ∀ f ∈ fs, f.1 ≤ f.2 := by
      intro f hf
      exact h f (by simp [hf])
    simp only [List.map_cons, prod]
    exact Nat.mul_le_mul hxy (ih ht)

def weighted : List (Nat × Nat) → Nat
  | [] => 0
  | (mass,k)::rest => mass * 2^k + weighted rest

/-- Weighted joint coverage bound after supplying each message fiber's
per-instance coverage estimate. W is the count of possible batches
accessible to any fixed message, P is the number of theory profiles. -/
theorem weighted_joint_bound (fibers : List (Nat × Nat)) (P W : Nat)
    (h : ∀ f ∈ fibers, f.1 * 2^f.2 ≤ P*W) :
    weighted fibers ≤ fibers.length * (P*W) := by
  induction fibers with
  | nil => simp [weighted]
  | cons f fs ih =>
    rcases f with ⟨mass,k⟩
    have hh : mass * 2^k ≤ P*W := h (mass,k) (by simp)
    have ht : ∀ f ∈ fs, f.1 * 2^f.2 ≤ P*W := by
      intro f hf
      exact h f (by simp [hf])
    have hrest := ih ht
    simp only [weighted, List.length_cons, Nat.succ_mul]
    omega

def totalMass : List (Nat × Nat) → Nat
  | [] => 0
  | f::rest => f.1 + totalMass rest

theorem guaranteed_status_cost (fibers : List (Nat × Nat)) (k : Nat)
    (h : ∀ f ∈ fibers, k ≤ f.2) :
    totalMass fibers * 2^k ≤ weighted fibers := by
  induction fibers with
  | nil => simp [totalMass, weighted]
  | cons f fs ih =>
    rcases f with ⟨mass,j⟩
    have hk := h (mass,j) (by simp)
    have hp : 2^k ≤ 2^j := Nat.pow_le_pow_right (by decide) hk
    have hm := Nat.mul_le_mul_left mass hp
    have ht : ∀ f ∈ fs, k ≤ f.2 := by
      intro f hf
      exact h f (by simp [hf])
    have hi := ih ht
    simp only [totalMass, weighted, Nat.add_mul]
    omega

theorem full_joint_cover_cost (fibers : List (Nat × Nat))
    (P U W a k : Nat)
    (hcount : fibers.length ≤ 2^a)
    (hlocal : ∀ f ∈ fibers, f.1 * 2^f.2 ≤ P*W)
    (hstatuses : ∀ f ∈ fibers, k ≤ f.2)
    (hcover : P*U ≤ totalMass fibers) :
    P*U*2^k ≤ 2^a*(P*W) := by
  have h1 := Nat.mul_le_mul_right (2^k) hcover
  have h2 := guaranteed_status_cost fibers k hstatuses
  have h3 := weighted_joint_bound fibers P W hlocal
  have h4 := Nat.mul_le_mul_right (P*W) hcount
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

/-- The exact exponential additive inequality in integer form. -/
theorem cancel_profile_cost (U W a k P : Nat) (hp : 0 < P)
    (h : P*U*2^k ≤ 2^a*(P*W)) :
    U*2^k ≤ 2^a*W := by
  have h' : P*(U*2^k) ≤ P*(2^a*W) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left h' hp

theorem hint_enumeration_sound (R : Nat → Nat → Prop)
    (decoder : Nat → Nat → Nat) (x b : Nat)
    (found : ∃ h, h < 2^b ∧ R x (decoder x h)) :
    ∃ w, R x w := by
  obtain ⟨h,_,hr⟩ := found
  exact ⟨decoder x h,hr⟩

#print axioms complement_decreases
#print axioms degree_bound_of_nonheavy
#print axioms prod_bound
#print axioms weighted_joint_bound
#print axioms guaranteed_status_cost
#print axioms full_joint_cover_cost
#print axioms cancel_profile_cost
#print axioms hint_enumeration_sound
end SharedWitness1113
