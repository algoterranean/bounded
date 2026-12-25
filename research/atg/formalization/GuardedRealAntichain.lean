import GuardedRealCuts
import Mathlib.Analysis.Real.Cardinality

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATGPaperIIIModNative PaperI.Native
noncomputable section

theorem realCut_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T : ℝ} (ht : 0<t) (hst : t≤s) (hs : s<1)
    (hT : 0<T) (hST : T≤S) (hS : S<1) :
    (∀ z,Provable (realCut p s t) z → Provable (realCut p S T) z) ↔ s≤S ∧ t≤T := by
  constructor
  · intro H
    constructor
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between
        (hT.trans_le hST).le hbad hs.le
      have hf := (realCut_mod_spectrum p ht hst hs ha hd had).mpr hr
      exact (not_lt_of_ge hl.le) ((realCut_mod_spectrum p hT hST hS ha hd had).mp (H _ hf))
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between hT.le hbad (hst.trans hs.le)
      have hf := (realCut_fixed_spectrum p q hpq ht hst hs ha hd had).mpr hr
      exact (not_lt_of_ge hl.le) ((realCut_fixed_spectrum p q hpq hT hST hS ha hd had).mp (H _ hf))
  · rintro ⟨h₁,h₂⟩ z hz
    apply derives_mono _ hz
    rintro w ⟨u,hu₁,hu₂,hu⟩
    exact ⟨u,hu₁.trans_le h₁,hu₂.trans_le h₂,hu⟩

theorem realCut_standard (p : Nat) [Fact p.Prime] (s t : ℝ) :
    Satisfies stdCanonical (realCut p s t) := by
  intro z hz n ss
  obtain ⟨u,_,_,hu⟩ := hz
  have hp := (Fact.out : p.Prime).pos
  rcases hu with (hv|⟨φ,rfl,ht⟩|⟨k,rfl⟩)|⟨E,C,hE,rfl⟩
  · exact std_satisfies_V0 _ hv n ss
  · exact (std_absoluteness φ n ss).mpr (ht _ _)
  · exact std_guardedNative u.a u.d _ (Nat.pow_pos hp) n ss
  · exact std_fixedPrefixGrant u.b u.e E C hE n ss

def ParetoParameter := Set.Ioo (0 : ℝ) (1/3)

def paretoTheory (p : Nat) (x : ParetoParameter) : Theory :=
  fun z => Provable (realCut p (1-x.val) x.val) z

theorem pareto_inclusion_eq (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x y : ParetoParameter) :
    (∀ z,paretoTheory p x z→paretoTheory p y z) ↔ x=y := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  have hy₁ : 0<y.val := y.property.1
  have hy₂ : y.val<1/3 := y.property.2
  change (∀ z, Provable (realCut p (1-x.val) x.val) z→
    Provable (realCut p (1-y.val) y.val) z) ↔ x=y
  rw [realCut_order p q hpq hx₁ (by linarith) (by linarith) hy₁ (by linarith) (by linarith)]
  constructor
  · intro h
    apply Subtype.ext
    linarith [h.1,h.2]
  · intro h
    subst y
    exact ⟨le_rfl,le_rfl⟩

theorem pareto_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Function.Injective (paretoTheory p) := by
  intro x y h
  apply (pareto_inclusion_eq p q hpq x y).mp
  intro z hz
  rwa [h] at hz

open scoped Cardinal
theorem pareto_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (paretoTheory p))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq (paretoTheory p) (pareto_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1/3)

#print axioms realCut_order
#print axioms realCut_standard
#print axioms pareto_inclusion_eq
#print axioms pareto_injective
#print axioms pareto_continuum
end
end ATG.GuardedResourcePrograms
