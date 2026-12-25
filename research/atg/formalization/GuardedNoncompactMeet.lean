import GuardedCompactNonfinite

/-! Rev941's external arbitrary meet caveat: an explicit decreasing
sequence of proper cut points has an actual common literal theory
with a closed-cut rational boundary. Every nonempty compact proper
family has an open-cut attained-minimum boundary, so this external
meet is not represented by any such compact family. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms
open Set
noncomputable section

def descendingRate (n : Nat) : ℝ := 1/2+1/(4*((n:ℝ)+1))
def descendingPoint (n : Nat) : ResourcePoint := (descendingRate n,1/4)
def limitPoint : ResourcePoint := (1/2,1/4)

theorem descendingRate_gt (n : Nat) : (1/2:ℝ)<descendingRate n := by
  have h : 0<(1:ℝ)/(4*((n:ℝ)+1)) := by positivity
  unfold descendingRate
  linarith

theorem descendingRate_le (n : Nat) : descendingRate n≤3/4 := by
  have h : (1:ℝ)/(4*((n:ℝ)+1))≤1/4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
    linarith
  unfold descendingRate
  linarith

theorem descendingPoint_proper (n : Nat) : properPoint (descendingPoint n) :=
  ⟨by have h:=descendingRate_gt n;change 0<descendingRate n;linarith,
    by norm_num [descendingPoint],by have h:=descendingRate_le n;change descendingRate n≤1;linarith,
    by norm_num [descendingPoint]⟩

theorem limitPoint_proper : properPoint limitPoint := by
  norm_num [properPoint,limitPoint]

theorem descendingRate_cofinal {r : ℝ} (hr : 1/2<r) :
    ∃ n : Nat,descendingRate n<r := by
  obtain ⟨n,hn⟩:=exists_nat_gt (1/(4*(r-1/2)))
  have hp : 0<4*(r-1/2) := by linarith
  have hh : (1:ℝ)<(n:ℝ)*(4*(r-1/2)) := (div_lt_iff₀ hp).mp hn
  have hden : 0<4*((n:ℝ)+1) := by positivity
  have hh' : (1:ℝ)/(4*((n:ℝ)+1))<r-1/2 := by
    apply (div_lt_iff₀ hden).mpr
    linarith [hh,hr]
  refine ⟨n,?_⟩
  unfold descendingRate
  linarith

theorem descendingRate_all_le_iff (r : ℝ) :
    (∀ n,r<descendingRate n)↔r≤1/2 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨n,hn⟩:=descendingRate_cofinal hn
    exact (not_lt_of_ge hn.le) (h n)
  · intro h n
    exact h.trans_lt (descendingRate_gt n)

def externalMeet (p q : Nat) : Theory :=
  compactCommon p q (Set.range descendingPoint)

theorem externalMeet_first_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (k a d : Nat) (ha:0<a) (had:a<d) :
    externalMeet p q (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d≤1/2 := by
  unfold externalMeet compactCommon
  rw [Set.forall_mem_range]
  have he (n : Nat) : mixedPointTheory p q (descendingPoint n) (universalClose (guardedNativeGrant a d (p^(k+1))))
      ↔ rate a d<descendingRate n := by
    have h:=descendingPoint_proper n
    unfold mixedPointTheory closedTwoPrimeConsequences
    rw [closedTwoPrime_first_spectrum p q hpq k h.1 h.2.2.1 h.1.le ha (ha.trans had) had]
    exact and_iff_right (universalClose_closed _)
  simp only [he]
  exact descendingRate_all_le_iff _

theorem compact_min_first_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hproper : ∀ u∈A,properPoint u)
    (u : ResourcePoint) (hu:u∈A) (hmin:∀ v∈A,u.1≤v.1)
    (k a d : Nat) (ha:0<a) (had:a<d) :
    compactCommon p q A (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<u.1 := by
  have he (v : ResourcePoint) (hv:v∈A) :
      mixedPointTheory p q v (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<v.1 := by
    have h:=hproper v hv
    unfold mixedPointTheory closedTwoPrimeConsequences
    rw [closedTwoPrime_first_spectrum p q hpq k h.1 h.2.2.1 h.1.le ha (ha.trans had) had]
    exact and_iff_right (universalClose_closed _)
  exact ⟨fun h=>(he u hu).mp (h u hu),fun h v hv=>(he v hv).mpr (h.trans_le (hmin v hv))⟩

/-- The actual infinite deductive meet is strictly larger than the
point at the real-limit boundary, as witnessed by a literal grant at
exact rate one-half. -/
theorem externalMeet_strict_limit (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    (∀ z,mixedPointTheory p q limitPoint z→externalMeet p q z) ∧
      ∃ z,externalMeet p q z ∧ ¬mixedPointTheory p q limitPoint z := by
  refine ⟨?_,?_⟩
  · intro z hz v hv
    obtain ⟨n,rfl⟩:=hv
    apply mixedPoint_mono p q hpq limitPoint_proper (descendingPoint_proper n) _ hz
    exact ⟨(descendingRate_gt n).le,le_rfl⟩
  · let z:=universalClose (guardedNativeGrant 1 2 p)
    have he : rate 1 2=(1/2:ℝ) := by norm_num [rate]
    refine ⟨z,?_,?_⟩
    · simpa [z,he] using (externalMeet_first_spectrum p q hpq 0 1 2 (by decide) (by decide)).mpr (le_of_eq he)
    · intro hz
      have h:= (closedTwoPrime_first_spectrum p q hpq 0 (by norm_num : 0<(1/2:ℝ))
        (by norm_num : (1/2:ℝ)≤1) (by norm_num : (0:ℝ)≤1/2) (show 0<1 by decide)
        (show 0<2 by decide) (show 1<2 by decide)).mp (by simpa [mixedPointTheory,closedTwoPrimeConsequences,limitPoint,z] using hz.2)
      rw [he] at h
      exact (lt_irrefl _ h)

/-- No nonempty compact proper family has exactly the literal theorem
set of the external infinite meet. The proof does NOT assume
the missing equality-boundary semantic countermodel. -/
theorem externalMeet_not_compact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA:IsCompact A) (hne:A.Nonempty)
    (hproper : ∀ u∈A,properPoint u) :
    ¬(externalMeet p q=compactCommon p q A) := by
  intro heq
  obtain ⟨u,hu,hmin⟩:=hA.exists_isMinOn hne continuous_fst.continuousOn
  have hspec (k a d : Nat) (ha:0<a) (had:a<d) :
      rate a d≤1/2 ↔ rate a d<u.1 := by
    rw [←externalMeet_first_spectrum p q hpq k a d ha had,heq]
    exact compact_min_first_spectrum p q hpq A hproper u hu (fun v hv=>hmin hv) k a d ha had
  have hhalf : rate 1 2=(1/2:ℝ) := by norm_num [rate]
  have hu1 := (hspec 0 1 2 (by decide) (by decide)).mp hhalf.le
  rw [hhalf] at hu1
  obtain ⟨a,d,ha,hd,had,hlo,hhi⟩:=exists_rate_between (by norm_num : 0≤(1/2:ℝ)) hu1 (hproper u hu).2.2.1
  exact (not_lt_of_ge ((hspec 0 a d ha had).mpr hhi)) hlo

/-- Among compact-family common theories, the limit point is the
greatest lower bound of the decreasing sequence, even though its
actual external meet lies strictly higher and is not compact. -/
theorem externalMeet_compact_relative_glb (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA:IsCompact A) (hne:A.Nonempty)
    (hproper : ∀ u∈A,properPoint u)
    (hbelow : ∀ z,compactCommon p q A z→externalMeet p q z) :
    ∀ z,compactCommon p q A z→mixedPointTheory p q limitPoint z := by
  have hdom := (actual_compact_order p q hpq A (Set.range descendingPoint) hA hproper
    (by rintro v ⟨n,rfl⟩;exact descendingPoint_proper n)).mp hbelow
  have hall (n : Nat) : ∃ u∈A,u.1≤descendingRate n ∧ u.2≤1/4 :=
    hdom _ ⟨n,rfl⟩
  let B := A∩{u : ResourcePoint | u.2≤1/4}
  have hB : IsCompact B := hA.inter_right (isClosed_le continuous_snd continuous_const)
  have hneB : B.Nonempty := by
    obtain ⟨u,hu,hs,ht⟩:=hall 0
    exact ⟨u,hu,ht⟩
  obtain ⟨u,hu,hmin⟩:=hB.exists_isMinOn hneB continuous_fst.continuousOn
  have hs : u.1≤1/2 := by
    by_contra! hh
    obtain ⟨n,hn⟩:=descendingRate_cofinal hh
    obtain ⟨v,hv,hv1,hv2⟩:=hall n
    have hm : u.1≤v.1 := hmin (show v∈B from ⟨hv,hv2⟩)
    exact (not_lt_of_ge (hm.trans hv1)) hn
  have hdu : dominates u limitPoint := ⟨hs,hu.2⟩
  intro z hz
  exact mixedPoint_mono p q hpq (hproper u hu.1) limitPoint_proper hdu (hz u hu.1)

#print axioms descendingRate_gt
#print axioms descendingRate_le
#print axioms descendingPoint_proper
#print axioms limitPoint_proper
#print axioms descendingRate_cofinal
#print axioms descendingRate_all_le_iff
#print axioms externalMeet_first_spectrum
#print axioms compact_min_first_spectrum
#print axioms externalMeet_strict_limit
#print axioms externalMeet_not_compact
#print axioms externalMeet_compact_relative_glb
end
end ATG.GuardedResourcePrograms
