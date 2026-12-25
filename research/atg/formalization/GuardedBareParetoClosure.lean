import GuardedBareRealCuts

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
noncomputable section

theorem barePareto_closed (p : Nat) (x : ParetoParameter) (z : FullFormula)
    (hz : Provable (bareParetoTheory p x) z) : bareParetoTheory p x z :=
  derives_replace (fun _ h=>h) hz

theorem barePareto_above_V0 (p : Nat) [Fact p.Prime] (x : ParetoParameter) :
    (∀ z,Provable V0.Axiom z → bareParetoTheory p x z) ∧
      ∃ z,bareParetoTheory p x z ∧ ¬Provable V0.Axiom z := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  have hs : 1-x.val<1 := by linarith
  have ht : x.val≤1-x.val := by linarith
  refine ⟨fun z hz=>derives_mono (fun z hz=>Or.inl hz) hz,?_⟩
  obtain ⟨a,d,ha,hd,had,_,hcut⟩ := exists_rate_between (x:=0) le_rfl (hx₁.trans_le ht) hs.le
  have hlt : a*d<a*(2*d) := by
    have hpos := Nat.mul_pos ha hd
    nlinarith
  have hn := (lower_strict_prime p ha (show 0<2*d by omega) hd hlt had).2.1
  refine ⟨guardedNativeGrant a d p,?_ ,?_⟩
  · exact (bareRealCut_mod_spectrum p hx₁ ht hs ha hd had).mpr hcut
  · intro hp
    exact hn (derives_mono (fun _ h=>Or.inl h) hp)

theorem barePareto_consistent (p : Nat) [Fact p.Prime] (x : ParetoParameter) :
    ¬bareParetoTheory p x .falsum := by
  intro h
  have hm := bareRealCut_standard p (1-x.val) x.val
  exact sound h stdCanonical hm (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩) (by simp [ContextHolds])

#print axioms barePareto_closed
#print axioms barePareto_above_V0
#print axioms barePareto_consistent
end
end ATG.GuardedResourcePrograms
