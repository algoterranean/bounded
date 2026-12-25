import GuardedRealAntichain

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATGPaperIIIModNative PaperI.Native
noncomputable section

/-- No true-bounded-facts enrichment: bare V0 plus exactly the two
open families of literal native axioms. -/
def bareRealCut (p : Nat) (s t : ℝ) (z : FullFormula) : Prop :=
  V0.Axiom z ∨
  (∃ a d k : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧ z=guardedNativeGrant a d (p^(k+1))) ∨
  (∃ a d : Nat,∃ E C,0<a ∧ 0<d ∧ a<d ∧ rate a d<t ∧
    parseMarked .search E=some C ∧ z=fixedPrefixGrant a d E C)

theorem bareRealCut_into_enriched (p : Nat) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) (z : FullFormula)
    (hz : Provable (bareRealCut p s t) z) : Provable (realCut p s t) z := by
  apply derives_replace _ hz
  intro w hw
  rcases hw with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
  · obtain ⟨u,_,_,hu₃,hu₄⟩ := pointAbove hst hs (x:=0) (y:=0)
      le_rfl le_rfl (ht.trans_le hst) ht
    exact .axiomOf ⟨u,hu₃,hu₄,Or.inl (Or.inl hv)⟩
  · obtain ⟨u,hu₁,_,hu₃,hu₄⟩ := pointAbove hst hs (rate_pos ha hd).le (y:=0) le_rfl h ht
    have hx : Provable (rationalK p a d u.b u.e) (guardedNativeGrant a d (p^(k+1))) :=
      .axiomOf (Or.inl (Or.inr (Or.inr ⟨k,rfl⟩)))
    have hy := rationalK_mono p hd u.he ((rate_le_iff hd u.hd).mp hu₁.le) (Nat.le_refl _) _ hx
    exact derives_mono (fun z hz=>⟨u,hu₃,hu₄,hz⟩) hy
  · obtain ⟨u,_,hu₂,hu₃,hu₄⟩ := pointAbove hst hs (x:=0) le_rfl (rate_pos ha hd).le (ht.trans_le hst) h
    have hx : Provable (rationalK p u.a u.d a d) (fixedPrefixGrant a d E C) :=
      .axiomOf (Or.inr ⟨_,_,hcode,rfl⟩)
    have hy := rationalK_mono p u.hd hd (Nat.le_refl _) ((rate_le_iff hd u.he).mp hu₂.le) _ hx
    exact derives_mono (fun z hz=>⟨u,hu₃,hu₄,hz⟩) hy

theorem bareRealCut_mod_spectrum (p : Nat) [Fact p.Prime] {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (bareRealCut p s t) (guardedNativeGrant a d p) ↔ rate a d<s := by
  constructor
  · intro h
    exact (realCut_mod_spectrum p ht hst hs ha hd had).mp (bareRealCut_into_enriched p ht hst hs _ h)
  · intro h
    exact .axiomOf (Or.inr (Or.inl ⟨a,d,0,ha,hd,had,h,by simp⟩))

theorem bareRealCut_fixed_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (bareRealCut p s t) (fixedPrefixGrant a d (markedCode q) (modCode q)) ↔ rate a d<t := by
  constructor
  · intro h
    exact (realCut_fixed_spectrum p q hpq ht hst hs ha hd had).mp (bareRealCut_into_enriched p ht hst hs _ h)
  · intro h
    exact .axiomOf (Or.inr (Or.inr ⟨a,d,_,_,ha,hd,had,h,modCode_valid q (Fact.out : q.Prime).pos,rfl⟩))

theorem bareRealCut_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T : ℝ} (ht : 0<t) (hst : t≤s) (hs : s<1)
    (hT : 0<T) (hST : T≤S) (hS : S<1) :
    (∀ z,Provable (bareRealCut p s t) z → Provable (bareRealCut p S T) z) ↔ s≤S ∧ t≤T := by
  constructor
  · intro H
    constructor
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between (hT.trans_le hST).le hbad hs.le
      have hf := (bareRealCut_mod_spectrum p ht hst hs ha hd had).mpr hr
      exact (not_lt_of_ge hl.le) ((bareRealCut_mod_spectrum p hT hST hS ha hd had).mp (H _ hf))
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between hT.le hbad (hst.trans hs.le)
      have hf := (bareRealCut_fixed_spectrum p q hpq ht hst hs ha hd had).mpr hr
      exact (not_lt_of_ge hl.le) ((bareRealCut_fixed_spectrum p q hpq hT hST hS ha hd had).mp (H _ hf))
  · rintro ⟨h₁,h₂⟩ z hz
    apply derives_mono _ hz
    intro w hw
    rcases hw with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₁,rfl⟩)
    · exact Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h.trans_le h₂,hcode,rfl⟩)

theorem bareRealCut_standard (p : Nat) [Fact p.Prime] (s t : ℝ) :
    Satisfies stdCanonical (bareRealCut p s t) := by
  intro z hz n ss
  have hp := (Fact.out : p.Prime).pos
  rcases hz with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
  · exact std_satisfies_V0 _ hv n ss
  · exact std_guardedNative a d _ (Nat.pow_pos hp) n ss
  · exact std_fixedPrefixGrant a d E C hcode n ss

def bareParetoTheory (p : Nat) (x : ParetoParameter) : Theory :=
  fun z=>Provable (bareRealCut p (1-x.val) x.val) z

theorem barePareto_inclusion_eq (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x y : ParetoParameter) :
    (∀ z,bareParetoTheory p x z→bareParetoTheory p y z) ↔ x=y := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  have hy₁ : 0<y.val := y.property.1
  have hy₂ : y.val<1/3 := y.property.2
  change (∀ z, Provable (bareRealCut p (1-x.val) x.val) z→
    Provable (bareRealCut p (1-y.val) y.val) z) ↔ x=y
  rw [bareRealCut_order p q hpq hx₁ (by linarith) (by linarith) hy₁ (by linarith) (by linarith)]
  constructor
  · intro h
    apply Subtype.ext
    linarith [h.1,h.2]
  · intro h
    subst y
    exact ⟨le_rfl,le_rfl⟩

theorem barePareto_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Function.Injective (bareParetoTheory p) := by
  intro x y h
  apply (barePareto_inclusion_eq p q hpq x y).mp
  intro z hz
  rwa [h] at hz

open scoped Cardinal
theorem barePareto_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (bareParetoTheory p))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq (bareParetoTheory p) (barePareto_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1/3)

#print axioms bareRealCut_into_enriched
#print axioms bareRealCut_mod_spectrum
#print axioms bareRealCut_fixed_spectrum
#print axioms bareRealCut_order
#print axioms bareRealCut_standard
#print axioms barePareto_inclusion_eq
#print axioms barePareto_continuum
end
end ATG.GuardedResourcePrograms
