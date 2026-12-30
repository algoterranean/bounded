import Std
namespace L1886.Noninitial

/-- The raw index-first comparator and uniqueness jointly force a strict index drop. -/
theorem lower_index {I W : Type} (ltI : I → I → Prop) (ltW : W → W → Prop)
    (idx : W → I) (Valid : W → Prop)
    (order : ∀ w z, ltW w z → ltI (idx w) (idx z) ∨ idx w = idx z)
    (unique : ∀ w z, Valid w → Valid z → idx w = idx z → w = z)
    (irrefl : ∀ w, ¬ ltW w w) (w z : W)
    (hw : Valid w) (hz : Valid z) (hl : ltW w z) : ltI (idx w) (idx z) := by
  cases order w z hl with
  | inl h => exact h
  | inr h =>
    have he := unique w z hw hz h
    subst z
    exact False.elim (irrefl w hl)

/-- All old fixed signature indices bounded by Jmax are avoided eventually. -/
theorem finite_support_avoided (j k Jmax : Nat) (hj : j ≤ Jmax)
    (hk : Jmax < k) : j ≠ k := by omega

/-- Fresh-message classification plus both nonwitness arguments establishes global safety locally. -/
theorem safe_split {M W : Type} (Old : M → Prop) (Fresh : M)
    (Sig : M → Prop) (Val : M → W → Prop)
    (classify : ∀ m, Sig m → Old m ∨ m = Fresh)
    (oldSafe : ∀ m w, Old m → ¬ Val m w)
    (newSafe : ∀ w, ¬ Val Fresh w) :
    ∀ m w, Sig m → ¬ Val m w := by
  intro m w hs
  cases classify m hs with
  | inl h => exact oldSafe m w h
  | inr h => subst m; exact newSafe w

/-- Once the exact comparator is safe, a genuine positive record is least. -/
theorem actual_min {W C : Type} (Val : W → Prop) (lt : W → W → Prop)
    (Cmp : W → C → Prop) (w : W)
    (safe : ∀ c, ¬ Cmp w c)
    (lift : ∀ z, Val z → lt z w → ∃ c, Cmp w c) :
    ∀ z, Val z → ¬ lt z w := by
  intro z hz hl
  obtain ⟨c,hc⟩ := lift z hz hl
  exact safe c hc

#print axioms lower_index
#print axioms finite_support_avoided
#print axioms safe_split
#print axioms actual_min
end L1886.Noninitial

namespace L1886.Noninitial
/-- Indexed prefix/suffix records give genuine complete two-rail coverage. -/
theorem packed_coverage {I : Type} (below : I → Prop) (neg pos : I → Prop)
    (hp : ∀ i, below i → neg i) (hs : ∀ i, ¬ below i → pos i) :
    ∀ i, neg i ∨ pos i := by
  classical
  intro i
  by_cases h : below i
  · exact Or.inl (hp i h)
  · exact Or.inr (hs i h)
#print axioms packed_coverage
end L1886.Noninitial
