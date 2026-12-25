import GuardedCrossedMeet

namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms
noncomputable section

def crossedMeet (p q : Nat) (s t S T b : ℝ) : Theory :=
  fun z => closedTwoPrimeConsequences p q S t b z ∧
    closedTwoPrimeConsequences p q s T b z

theorem crossedMeet_contains_minimum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : s<S) (hT : t<T)
    (hS1 : S≤1) (hT1 : T≤1) (hbs : b≤s) (hbt : b≤t) :
    ∀ z, closedTwoPrimeConsequences p q s t b z→crossedMeet p q s t S T b z := by
  intro z hz
  exact ⟨(closedTwoPrime_order p q hpq hs ht (hs.trans hS) ht (hS.le.trans hS1)
    (hT.le.trans hT1) hS1 (hT.le.trans hT1) hbs hbt (hbs.trans hS.le) hbt).mpr
    ⟨hS.le,le_rfl⟩ z hz,
    (closedTwoPrime_order p q hpq hs ht hs (ht.trans hT) (hS.le.trans hS1)
    (hT.le.trans hT1) (hS.le.trans hS1) hT1 hbs hbt hbs (hbt.trans hT.le)).mpr
    ⟨le_rfl,hT.le⟩ z hz⟩

/-- A true strict inclusion of deductive consequence sets (not just
    separation of two specific theories). -/
theorem crossedMeet_strict_subset (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : s<S) (hT : t<T)
    (hS1 : S≤1) (hT1 : T≤1) (hbs : b≤s) (hbt : b≤t) :
    (∀ z,closedTwoPrimeConsequences p q s t b z→crossedMeet p q s t S T b z) ∧
    ∃ z,crossedMeet p q s t S T b z ∧ ¬closedTwoPrimeConsequences p q s t b z := by
  refine ⟨crossedMeet_contains_minimum p q hpq hs ht hS hT hS1 hT1 hbs hbt,?_⟩
  obtain ⟨z,hz,hp,hq,hn⟩:=crossed_closed_meet_strict p q hpq hs.le ht.le hS hT hS1 hT1 hbs hbt
  exact ⟨z,⟨⟨hz,hp⟩,⟨hz,hq⟩⟩,fun h=>hn h.2⟩

theorem crossedMeet_first_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : s<S) (hT : t<T)
    (hS1 : S≤1) (hT1 : T≤1) (hbs : b≤s) (hbt : b≤t)
    (k a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) :
    crossedMeet p q s t S T b (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<s := by
  change (_ ∧ _) ↔ _
  constructor
  · intro h
    exact (closedTwoPrime_first_spectrum p q hpq k hs (hS.le.trans hS1) hbs ha hd had).mp h.2.2
  · intro h
    exact ⟨⟨universalClose_closed _,(closedTwoPrime_first_spectrum p q hpq k (hs.trans hS) hS1
      (hbs.trans hS.le) ha hd had).mpr (h.trans hS)⟩,
      ⟨universalClose_closed _,(closedTwoPrime_first_spectrum p q hpq k hs (hS.le.trans hS1)
        hbs ha hd had).mpr h⟩⟩

theorem crossedMeet_second_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : s<S) (hT : t<T)
    (hS1 : S≤1) (hT1 : T≤1) (hbs : b≤s) (hbt : b≤t)
    (k a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) :
    crossedMeet p q s t S T b (universalClose (guardedNativeGrant a d (q^(k+1)))) ↔ rate a d<t := by
  change (_ ∧ _) ↔ _
  constructor
  · intro h
    exact (closedTwoPrime_second_spectrum p q hpq k ht (hT.le.trans hT1) hbt ha hd had).mp h.1.2
  · intro h
    exact ⟨⟨universalClose_closed _,(closedTwoPrime_second_spectrum p q hpq k ht (hT.le.trans hT1)
      hbt ha hd had).mpr h⟩,
      ⟨universalClose_closed _,(closedTwoPrime_second_spectrum p q hpq k (ht.trans hT) hT1
        (hbt.trans hT.le) ha hd had).mpr (h.trans hT)⟩⟩

#print axioms crossedMeet_contains_minimum
#print axioms crossedMeet_strict_subset
#print axioms crossedMeet_first_spectrum
#print axioms crossedMeet_second_spectrum
end
end ATG.GuardedDualPrograms
