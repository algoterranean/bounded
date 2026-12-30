import Std

namespace ROOT2943

/-- If the security parameter is paid by log of the explicit candidate size,
then the whole exhaustive challenge space is at most a fixed-power cost.
Here h is any bitlength upper bound with 2^h ≤ 2·s. -/
theorem exhaustive_paid {s h a : Nat} (hh : 2^h ≤ 2*s) :
    2^(a*h) ≤ (2*s)^a := by
  rw [Nat.mul_comm a h, Nat.pow_mul]
  exact Nat.pow_le_pow_left hh a

/-- A polynomial candidate/inverter size fits an exponentially secure
parameter when it is chosen logarithmically from the explicit size. -/
theorem security_fit {s h a b : Nat} (hs : s ≤ 2^h)
    (hab : b ≤ a) :
    s^b ≤ 2^(a*h) := by
  calc
    s^b ≤ (2^h)^b := Nat.pow_le_pow_left hs b
    _ = 2^(h*b) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(h*a) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left h hab)
    _ = 2^(a*h) := by rw [Nat.mul_comm]

/-- A fixed finite exhaustive deterministic scan finds a bad seed when at
least one exists. This is the executable witness-selection kernel; the
size bound is proved separately from actual explicit circuit input length. -/
def findSeed {X : Type} (bad : X → Bool) : List X → Option X
  | [] => none
  | x::xs => if bad x then some x else findSeed bad xs

theorem findSeed_some {X : Type} (bad : X → Bool) (xs : List X)
    (h : ∃ x ∈ xs, bad x=true) :
    ∃ x, findSeed bad xs=some x ∧ bad x=true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : bad x
    · obtain ⟨y,hy,hby⟩ := h
      have hmem : y ∈ xs := by
        simp only [List.mem_cons] at hy
        rcases hy with heq | hy
        · subst y; simp_all
        · exact hy
      obtain ⟨z,hz,hbz⟩ := ih ⟨y,hmem,hby⟩
      exact ⟨z,by simp [findSeed,hx,hz],hbz⟩
    · exact ⟨x,by simp [findSeed,hx],hx⟩

/-- If a circuit successfully verifies every actual SAT witness challenge,
its extracted assignment inverts every image. The supplied challenge item
of a bad seed is a positive counterexample, not a refutation certificate. -/
theorem bad_seed_counterexample {X Y F W : Type}
    (f : X → Y) (formula : Y → F) (wit : X → W)
    (out : F → W) (extract : W → X) (Val : F → W → Prop)
    (total : ∀ x, Val (formula (f x)) (wit x))
    (sound : ∀ y w, Val (formula y) w → f (extract w)=y)
    (hard : ¬ ∀ x, f (extract (out (formula (f x))))=f x) :
    ∃ F0 w, Val F0 w ∧ ¬ Val F0 (out F0) := by
  classical
  apply Classical.byContradiction
  intro h
  apply hard
  intro x
  apply sound
  exact Classical.byContradiction (fun hv => h ⟨formula (f x),wit x,total x,hv⟩)

#print axioms exhaustive_paid
#print axioms security_fit
#print axioms findSeed_some
#print axioms bad_seed_counterexample
end ROOT2943
