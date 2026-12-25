import TV0ClosedSemanticInterval

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIModTheory ATGPaperIIINativeOnly
noncomputable section

/-- One actual whole-family model separates any larger rational modular
    probe strictly above the corresponding real cut. -/
theorem twoPrime_semantic_omit_first (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (hbs : b≤s) {e f : Nat}
    (he : 0<e) (hf : 0<f) (hef : e<f) (hcut : s<rate e f) :
    ∃ G : GuardedSeed,Satisfies (hull G) (closedTwoPrime p q s t b) ∧
      ∃ n : NEnv (hull G),∃ ss : SEnv (hull G),
        ¬Holds (hull G) n ss (universalClose (guardedNativeGrant e f p)) := by
  obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hs.le hcut (rate_proper hf hef).le
  have hs1 : s≤1 := (hcut.trans (rate_proper hf hef)).le
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed q p (Ne.symm hpq) ha hd hf ((rate_lt_iff hd hf).mp hhi) hef
  have hp := (Fact.out : p.Prime).pos
  have homit := actual_omit_guardedModGrant G e f (a*f+2*e*d) (3*d*f) p hp hL hhost hguard hfail
  refine ⟨G,?_,targetEnv G (a*f+2*e*d) (3*d*f) p,fun _=>inputStr G,?_⟩
  · apply closedSeed_satisfies
    intro z hz n ss
    obtain ⟨u,v,hu,hv,huv,hr,hproof⟩ := twoPrime_ax_into_upperAug p q hs hs1 hbs z hz
    have hpr := upperAug_mono q hv ((rate_le_iff hv hd).mp (hr.trans hlo).le) _ hproof
    exact sound hpr (hull G) hsource n ss (by simp [ContextHolds])
  · intro h
    have hh := universalClose_elim (hull G) (guardedNativeGrant e f p)
      (targetEnv G (a*f+2*e*d) (3*d*f) p) (targetEnv G (a*f+2*e*d) (3*d*f) p)
      (fun _=>inputStr G) (fun _=>inputStr G) h
    apply homit
    intro hg
    exact (nativeOnly_iff _ (actual_satisfies_V0 G) p hp _ _).mp (hh hg)

def semanticClosed (T : Theory) : Theory := fun z =>
  fullScoped 0 0 z ∧ ∀ M : Model.{0,0},Satisfies M T→∀ n s,Holds M n s z

theorem semanticClosed_twoPrime_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : 0<S) (hT : 0<T)
    (hs1 : s≤1) (ht1 : t≤1) (hbs : b≤s) (hbt : b≤t) (hbS : b≤S) (hbT : b≤T) :
    (∀ z,semanticClosed (closedTwoPrime p q s t b) z →
      semanticClosed (closedTwoPrime p q S T b) z) ↔ s≤S ∧ t≤T := by
  constructor
  · intro H
    constructor
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hS.le hbad hs1
      let z := universalClose (guardedNativeGrant a d p)
      have hz : closedTwoPrime p q s t b z :=
        ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,hd,had,hhi,by simp⟩),rfl⟩
      have hsem := H z ⟨universalClose_closed _,fun M hM n ss=>hM z hz n ss⟩
      obtain ⟨G,hG,n,ss,hnot⟩ := twoPrime_semantic_omit_first p q hpq (t:=T) hS hbS ha hd had hlo
      exact hnot (hsem.2 (hull G) hG n ss)
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hT.le hbad ht1
      let z := universalClose (guardedNativeGrant a d q)
      have hz : closedTwoPrime p q s t b z :=
        ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,0,ha,hd,had,hhi,by simp⟩)),rfl⟩
      have hsem := H z ⟨universalClose_closed _,fun M hM n ss=>hM z hz n ss⟩
      obtain ⟨G,hG,n,ss,hnot⟩ := twoPrime_semantic_omit_first q p (Ne.symm hpq) (t:=S) hT hbT ha hd had hlo
      have hG' : Satisfies (hull G) (closedTwoPrime p q S T b) := by
        apply closedSeed_satisfies
        intro w hw n ss
        exact (closedSeed_models_iff _ _).mp hG w ((twoPrimeCut_swap p q S T b w).mp hw) n ss
      exact hnot (hsem.2 (hull G) hG' n ss)
  · rintro ⟨h₁,h₂⟩ z ⟨hz,hsem⟩
    refine ⟨hz,?_⟩
    intro M hm n ss
    apply hsem M _ n ss
    intro w hw n ss
    obtain ⟨v,hv,rfl⟩ := hw
    apply hm _ ⟨v,?_,rfl⟩ n ss
    rcases hv with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₁,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₂,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩))

def semanticMixedPareto (p q : Nat) (x : ParetoParameter) : Theory :=
  semanticClosed (closedTwoPrime p q (1-x.val) x.val 0)

theorem semanticMixedPareto_inclusion_eq (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x y : ParetoParameter) :
    (∀ z,semanticMixedPareto p q x z→semanticMixedPareto p q y z) ↔ x=y := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  have hy₁ : 0<y.val := y.property.1
  have hy₂ : y.val<1/3 := y.property.2
  unfold semanticMixedPareto
  rw [semanticClosed_twoPrime_order p q hpq (by linarith : 0<1-x.val) hx₁
    (by linarith : 0<1-y.val) hy₁ (by linarith) (by linarith)
    (by linarith) hx₁.le (by linarith) hy₁.le]
  constructor
  · intro h; apply Subtype.ext; linarith [h.1,h.2]
  · intro h; subst y; exact ⟨le_rfl,le_rfl⟩

theorem semanticMixedPareto_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Function.Injective (semanticMixedPareto p q) := by
  intro x y h
  apply (semanticMixedPareto_inclusion_eq p q hpq x y).mp
  intro z hz
  rwa [h] at hz

open scoped Cardinal
theorem semanticMixedPareto_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (semanticMixedPareto p q))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq (semanticMixedPareto p q) (semanticMixedPareto_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1/3)

#print axioms twoPrime_semantic_omit_first
#print axioms semanticClosed_twoPrime_order
#print axioms semanticMixedPareto_inclusion_eq
#print axioms semanticMixedPareto_continuum
end
end ATG.GuardedResourcePrograms
