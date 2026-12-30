import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.ModRange2887

-- The perfect-acceptance proof yields these local modular identities.
-- The recurrence has no wrap once the child bounds are derived backwards.
theorem localRange (p k a b c : Nat) (hp : 2^(k+1) < p)
    (ha : a ≤ 2^k) (hb : b ≤ 2^k) (hc : c = (a+b)%p) :
    c = a+b ∧ c ≤ 2^(k+1) := by
  have hs : a+b ≤ 2^(k+1) := by rw [Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hs hp)] at hc
  exact ⟨hc, hc ▸ hs⟩

def Bounds (C : List Bool → Nat) (n : Nat) : Prop :=
  ∀ w k, w.length+k=n → C w ≤ 2^k

theorem backwardBounds (C : List Bool → Nat) (p n : Nat)
    (hp : 2^n < p)
    (leaf : ∀ w, w.length=n → C w ≤ 1)
    (step : ∀ w, w.length<n →
       C w = (C (w++[false])+C (w++[true])) % p) :
    Bounds C n := by
  intro w k hk
  induction k generalizing w with
  | zero => simpa using leaf w (by omega)
  | succ k ih =>
    have h0 : (w++[false]).length+k=n := by simp; omega
    have h1 : (w++[true]).length+k=n := by simp; omega
    have hp' : 2^(k+1)<p :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hp
    exact (localRange p k _ _ _ hp' (ih _ h0) (ih _ h1) (step w (by omega))).2

theorem zeroEdge (C : List Bool → Nat) (p n : Nat)
    (hp : 2^n<p) (bound : Bounds C n)
    (step : ∀ w, w.length<n →
      C w = (C (w++[false])+C (w++[true])) % p)
    (w : List Bool) (hw : w.length<n) (hz : C w=0) :
    C (w++[false])=0 ∧ C (w++[true])=0 := by
  let k := n-w.length-1
  have h0 : (w++[false]).length+k=n := by simp [k]; omega
  have h1 : (w++[true]).length+k=n := by simp [k]; omega
  have hp' : 2^(k+1)<p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)) hp
  have he := (localRange p k _ _ _ hp' (bound _ _ h0) (bound _ _ h1) (step w hw)).1
  omega

theorem allZero (C : List Bool → Nat) (p n : Nat)
    (hp : 2^n<p)
    (leaf : ∀ w, w.length=n → C w≤1)
    (step : ∀ w, w.length<n →
      C w = (C (w++[false])+C (w++[true])) % p)
    (root : C []=0) :
    ∀ w, w.length≤n → C w=0 := by
  have bound := backwardBounds C p n hp leaf step
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact root
  | append_singleton w a ih =>
    have hlen : w.length<n := by simp at hw; omega
    have hz := ih (by omega)
    have hh := zeroEdge C p n hp bound step w hlen hz
    cases a
    · exact hh.1
    · exact hh.2

#print axioms localRange
#print axioms backwardBounds
#print axioms zeroEdge
#print axioms allZero
end ATG.ModRange2887
