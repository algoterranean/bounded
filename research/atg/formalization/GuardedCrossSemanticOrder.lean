import TV0MixedSemanticOrder
import PaperIIIGenericScanSource

/-! Paper III Rev941 cross-placement of the checked native resource
families. Positive transfer uses the actual supplied physical scanner,
not a general interpreter oracle. Negative transfer uses one common
containing-characteristic hull for every axiom of the real-cut theory. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIModNative PaperI.Native
open ATGPaperIIICNClosedGuard ATGPaperIIICNBareNative ATGPaperIIIGenericScanSource
noncomputable section

/-- Same-scale fixed scanner implies the literal guarded modular grant,
in every bare V0 model. This transports to precisely the guard used by
the resource theories, not a different formula. -/
theorem actual_fixed_to_guarded (M : Model) (HV : Satisfies M V0.Axiom)
    (m a d : Nat) (hm : 0<m) (ha : 0<a)
    (H : ∀ n : NEnv M,∀ s : SEnv M,
      Holds M n s (fixedPrefixGrant a d (markedCode m) (modCode m))) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (guardedNativeGrant a d m) := by
  have h := exact_fixed_grant_implies_H M HV m a d hm ha H
  exact (closedNativeH_iff_pureNativeH M HV m a d hm).mp h

/-- One full-anchor containing stage covers every smaller interpreter
grant and every guarded grant of its own characteristic, at arbitrary
real modular coordinate. TrueFact is only used in this containing
proof system, not in the bare real-cut definition. -/
theorem bareRealCut_into_upperAug_at (p : Nat) {s t : ℝ} {a d : Nat}
    (hd : 0<d) (hcap : t≤rate a d) (z : FullFormula)
    (hz : bareRealCut p s t z) : Provable (upperAug p a d) z := by
  rcases hz with hv|⟨b,e,k,hb,he,hbe,hr,rfl⟩|⟨b,e,E,C,hb,he,hbe,hr,hcode,rfl⟩
  · exact .axiomOf (Or.inl (Or.inl hv))
  · exact .impI (.axiomOf (Or.inl (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))))
  · have hsmall : Provable (upperAug p b e) (fixedPrefixGrant b e E C) :=
      .axiomOf (Or.inl (Or.inr (Or.inr (Or.inr ⟨E,C,hcode,rfl⟩))))
    exact upperAug_mono p he ((rate_le_iff he hd).mp (hr.trans_le hcap).le) _ hsmall

/-- Every opposite-prime divisor target strictly above the interpreter
coordinate can be falsified in an actual whole-family model. No finite
subset or simultaneous two-false-probe conjunction is substituted. -/
theorem bareRealCut_semantic_omit_opposite_divisor (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (m : Nat) (hm : 0<m) (hdiv : q∣m)
    {s t : ℝ} (ht : 0<t) {a d : Nat} (_ha : 0<a) (hd : 0<d)
    (had : a<d) (hlarge : t<rate a d) :
    ∃ G : GuardedSeed,Satisfies (hull G) (closedResourceTheory p s t) ∧
      ∃ n : NEnv (hull G),∃ ss : SEnv (hull G),
        ¬Holds (hull G) n ss (universalClose (guardedNativeGrant a d m)) := by
  obtain ⟨c,e,hc,he,hce,hlo,hhi⟩ := exists_rate_between ht.le hlarge (rate_proper hd had).le
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed p q hpq hc he hd ((rate_lt_iff he hd).mp hhi) had
  have hq := (Fact.out : q.Prime).pos
  let n := targetEnv G (c*d+2*a*e) (3*e*d) q
  let ss : SEnv (hull G) := fun _=>inputStr G
  have homit := actual_omit_guardedModGrant G a d (c*d+2*a*e) (3*e*d) q hq hL hhost hguard hfail
  refine ⟨G,?_,n,ss,?_⟩
  · apply closedSeed_satisfies
    intro z hz ni si
    exact sound (bareRealCut_into_upperAug_at p he hlo.le z hz)
      (hull G) hsource ni si (by simp [ContextHolds])
  · intro H
    have hw := universalClose_elim (hull G) (guardedNativeGrant a d m) n n ss ss H
    apply homit
    intro hg
    exact mod_project_at _ (actual_satisfies_V0 G) m q hm hq hdiv _ _
      ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp (hw hg))

/-- Below the general interpreter coordinate, every fixed positive
modulus (including composite moduli) is semantically present. -/
theorem bareRealCut_semantic_mod_below (p m : Nat) (hm : 0<m)
    {s t : ℝ} {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d)
    (hcut : rate a d<t) :
    semanticClosed (closedResourceTheory p s t) (universalClose (guardedNativeGrant a d m)) := by
  refine ⟨universalClose_closed _,?_⟩
  intro M H
  have HO := (closedSeed_models_iff M (bareRealCut p s t)).mp H
  have HV : Satisfies M V0.Axiom := fun z hz=>HO z (Or.inl hz)
  have hfixed : ∀ n : NEnv M,∀ ss : SEnv M,
      Holds M n ss (fixedPrefixGrant a d (markedCode m) (modCode m)) :=
    HO _ (Or.inr (Or.inr ⟨a,d,_,_,ha,hd,had,hcut,modCode_valid m hm,rfl⟩))
  have h := actual_fixed_to_guarded M HV m a d hm ha hfixed
  have hT : Satisfies M (fun z : FullFormula=>z=guardedNativeGrant a d m) := by
    intro z hz n ss
    subst z
    exact h n ss
  exact closedSeed_satisfies M _ hT _ ⟨_,rfl,rfl⟩

/-- Actual semantic cross-characteristic placement at proper real cuts.
The source first axis must fit into the target's general interpreter
axis; source's own interpreter axis is weaker than its first axis.
This is about semantic closed consequence sets, not unproved
completeness of the custom literal proof calculus. -/
theorem semanticClosed_cross_prime_order (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t S T : ℝ}
    (_ht : 0<t) (hts : t≤s) (hs1 : s≤1) (hT : 0<T) :
    (∀ z,semanticClosed (closedResourceTheory p s t) z →
      semanticClosed (closedResourceTheory q S T) z) ↔ s≤T := by
  constructor
  · intro H
    by_contra! hbad
    obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hT.le hbad hs1
    let z := universalClose (guardedNativeGrant a d p)
    have hv : closedResourceTheory p s t z :=
      ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,hd,had,hhi,by simp⟩),rfl⟩
    have hsem := H z ⟨universalClose_closed _,fun M HM n ss=>HM z hv n ss⟩
    obtain ⟨G,hG,n,ss,hnot⟩ := bareRealCut_semantic_omit_opposite_divisor q p
      (Ne.symm hpq) p (Fact.out : p.Prime).pos (dvd_refl p) (s:=S) hT ha hd had hlo
    exact hnot (hsem.2 (hull G) hG n ss)
  · intro hsT z ⟨hz,hproof⟩
    refine ⟨hz,?_⟩
    intro M HM n ss
    apply hproof M _ n ss
    apply closedSeed_satisfies
    have HO := (closedSeed_models_iff M (bareRealCut q S T)).mp HM
    have HV : Satisfies M V0.Axiom := fun w hw=>HO w (Or.inl hw)
    intro w hw ni si
    rcases hw with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
    · exact HV w hv ni si
    · have hm : 0<p^(k+1) := Nat.pow_pos (Fact.out : p.Prime).pos
      have hf := HO _ (Or.inr (Or.inr
        ⟨a,d,markedCode (p^(k+1)),modCode (p^(k+1)),ha,hd,had,
          hr.trans_le hsT,modCode_valid _ hm,rfl⟩))
      exact actual_fixed_to_guarded M HV _ a d hm ha hf ni si
    · exact HO _ (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,
        hr.trans_le (hts.trans hsT),hcode,rfl⟩)) ni si

#print axioms actual_fixed_to_guarded
#print axioms bareRealCut_into_upperAug_at
#print axioms bareRealCut_semantic_omit_opposite_divisor
#print axioms bareRealCut_semantic_mod_below
#print axioms semanticClosed_cross_prime_order
end
end ATG.GuardedResourcePrograms
