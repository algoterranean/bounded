import Std
namespace Root2359

def RecordHigh (K : Nat → Nat) (S : Nat → Prop) (n : Nat) : Prop :=
  ∀ s, s < n → S s → K s < K n

def DelayedHigh (K : Nat → Nat) (seen : Nat → Nat → Prop) (n : Nat) : Prop :=
  ∀ s, s < n → seen n s → K s < K n

theorem trueRecordPasses (K : Nat → Nat) (S : Nat → Prop)
    (seen : Nat → Nat → Prop) (n : Nat)
    (sound : ∀ t s, seen t s → S s) (r : RecordHigh K S n) :
    DelayedHigh K seen n := by
  intro s hs hseen
  exact r s hs (sound n s hseen)

theorem knownEarlierBlocks (K : Nat → Nat) (seen : Nat → Nat → Prop)
    (n s : Nat) (h : s<n) (hs : seen n s) (hk : K n ≤ K s) :
    ¬ DelayedHigh K seen n := by
  intro hr
  have hh := hr s h hs
  omega

theorem boundedLevelsStop (K : Nat → Nat) (seen : Nat → Nat → Prop)
    (B T n : Nat) (earlier : Nat → Nat)
    (bound : K n ≤ B) (late : T < n)
    (old : ∀ k, k≤B → earlier k ≤ T)
    (discovered : ∀ k, k≤B → seen n (earlier k))
    (level : ∀ k, k≤B → K (earlier k)=k) :
    ¬ DelayedHigh K seen n := by
  apply knownEarlierBlocks K seen n (earlier (K n))
  · have := old (K n) bound
    omega
  · exact discovered (K n) bound
  · rw [level (K n) bound]
    exact Nat.le_refl _

theorem conflictProjects {A : Type} (S : Nat → A → Prop)
    (V : Nat → A → Prop) (n : Nat) (a : A)
    (ha : S n a) (hv : V n a) : ∃ b, S n b ∧ V n b :=
  ⟨a, ha, hv⟩

theorem guardForcesEarlierSpec (r j : Nat) (valid : Nat → Prop)
    (guard : ∀ i, i≤r → ¬ valid i) (v : valid j) : r<j := by
  apply Nat.lt_of_not_ge
  intro h
  exact guard j h v

theorem finiteEnumerationHit {A : Type} (L : List A) (p : A → Bool) :
    L.any p = true ↔ ∃ a, a ∈ L ∧ p a = true := by
  simp only [List.any_eq_true]

#print axioms trueRecordPasses
#print axioms knownEarlierBlocks
#print axioms boundedLevelsStop
#print axioms conflictProjects
#print axioms guardForcesEarlierSpec
#print axioms finiteEnumerationHit
end Root2359
