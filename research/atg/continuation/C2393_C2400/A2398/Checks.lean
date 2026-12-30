import Std
namespace A2398
theorem weightedCount (hits mass total bound : Nat)
    (h : hits * mass ≤ total) (hb : total ≤ bound) :
    hits * mass ≤ bound := Nat.le_trans h hb
theorem effectiveCount (hits mass bound : Nat) (hm : 0 < mass)
    (h : hits * mass ≤ bound) : hits ≤ bound := by
  have h' : hits * 1 ≤ hits * mass := Nat.mul_le_mul_left _ hm
  simpa using Nat.le_trans h' h
theorem profileInclusion {A : Type} (P Q : A → Prop)
    (implies : ∀ a,P a → Q a) (noQ : ¬ ∃ a,Q a) :
    ¬ ∃ a,P a := by
  rintro ⟨a,ha⟩
  exact noQ ⟨a,implies a ha⟩
theorem coverCount (hits b c : Nat) (h : hits ≤ b) :
    hits * c ≤ b * c := Nat.mul_le_mul_right c h
theorem noUniformDegree (d c : Nat) (h : d<c) :
    ¬ c≤d := by omega
#print axioms weightedCount
#print axioms effectiveCount
#print axioms profileInclusion
#print axioms coverCount
#print axioms noUniformDegree
end A2398
