import Std
namespace L1878

/-- A right-inverse normalization of a profile preserves every field factoring through it. -/
theorem normalize_field {C Q A : Type} (profile : C → Q) (rep : Q → C)
    (h : ∀ c, profile (rep (profile c)) = profile c)
    (field : Q → A) (c : C) :
    field (profile (rep (profile c))) = field (profile c) := congrArg field (h c)

/-- Replacing a row by its canonical representative does not change the exact residual predicate. -/
theorem normalize_residual {C Q W : Type} (profile : C → Q) (rep : Q → C)
    (h : ∀ c, profile (rep (profile c)) = profile c)
    (Val : Q → W → Prop) (c : C) (w : W) (hw : Val (profile c) w) :
    Val (profile (rep (profile c))) w := by rw [h c]; exact hw

/-- Equal contribution, including all syndrome-relevant fields, preserves the global verifier. -/
theorem normalize_syndrome {Q A C : Type} (profile : C → Q) (rep : Q → C)
    (h : ∀ c, profile (rep (profile c)) = profile c)
    (contribution : Q → A) (combine : A → A → A) (c : C) (other t : A)
    (ok : combine (contribution (profile c)) other = t) :
    combine (contribution (profile (rep (profile c)))) other = t := by rw [h c]; exact ok

/-- Raw overflow projects novel profile, rather than novel literal row. -/
def Overflow {C W Q : Type} (Valid : W → Prop) (row : W → C)
    (profile : C → Q) (D : Q → Prop) (w : W) :=
  Valid w ∧ ¬ D (profile (row w))
theorem overflow_profiles {C W Q : Type} (Valid : W → Prop) (row : W → C)
    (profile : C → Q) (D : Q → Prop) (w : W)
    (hw : Overflow Valid row profile D w) :
    Valid w ∧ ¬ D (profile (row w)) := hw

theorem wanted_key {Q K : Type} (requires : Q → K → Prop)
    (known : K → Prop) (liftable : Q → Prop)
    (lift : ∀ q, (∀ k, requires q k → known k) → liftable q)
    (q : Q) (n : ¬ liftable q) : ∃ k, requires q k ∧ ¬ known k := by
  classical
  by_cases h : ∃ k, requires q k ∧ ¬ known k
  · exact h
  · exact False.elim (n (lift q (fun k hk => by
      by_cases p : known k
      · exact p
      · exact False.elim (h ⟨k,hk,p⟩))))

theorem quotient_fuel (d p Q A : Nat) (hd : d ≤ Q) (hp : p ≤ A) :
    d + p ≤ Q + A := by omega

#print axioms normalize_field
#print axioms normalize_residual
#print axioms normalize_syndrome
#print axioms overflow_profiles
#print axioms wanted_key
#print axioms quotient_fuel
end L1878
