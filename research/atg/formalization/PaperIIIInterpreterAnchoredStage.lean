import PaperIIIInterpreterFamilyEquivalence
import GuardedOriginalUpperStrict

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATG.GuardedResourcePrograms
open ATGPaperIIIModTheory ATGPaperIIINativeOnly ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIITrace ATG.GuardedRationalScales ATGPaperIIIModNative
open ATGPaperIIIInterpreterGrant ATGPaperIIINativeFixedFamilyReverse
open Filter PaperI.NativeFormula PaperI.Native
noncomputable section

/-- The prime-anchored optional true bounded source, with the single
    original interpreter grant in place of the entire fixed-code family. -/
def anchoredStage (p a d : Nat) (f : FullFormula) : Prop :=
  V0.Axiom f ∨
  (∃ φ : Formula,f=.bounded φ ∧ ∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s φ) ∨
  (∃ e : Nat,f=nativeOnly (p^(e+1))) ∨
  f=BGrant a d

theorem anchoredStage_models_iff_upperSource (M : Model) (p a d : Nat) (ha:0<a) :
    Satisfies M (anchoredStage p a d) ↔ Satisfies M (upperSource p a d) := by
  constructor
  · intro H
    have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
    have hB:=H (BGrant a d) (Or.inr (Or.inr (Or.inr rfl)))
    intro z hz n s
    rcases hz with hV|hT|hM|⟨E,C,hE,rfl⟩
    · exact HV z hV n s
    · exact H z (Or.inr (Or.inl hT)) n s
    · exact H z (Or.inr (Or.inr (Or.inl hM))) n s
    · exact B_native_fixed_grant M HV a d ha hB E C hE n s
  · intro H
    have HV : Satisfies M V0.Axiom := fun z hz=>H z (Or.inl hz)
    have hAll : ∀ E C,parseMarked .search E=some C→
        ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (fixedPrefixGrant a d E C) :=
      fun E C he=>H _ (Or.inr (Or.inr (Or.inr ⟨E,C,he,rfl⟩)))
    intro z hz n s
    rcases hz with hV|hT|hM|rfl
    · exact HV z hV n s
    · exact H z (Or.inr (Or.inl hT)) n s
    · exact H z (Or.inr (Or.inr (Or.inl hM))) n s
    · exact fixed_family_implies_B M HV a d ha hAll n s

theorem anchoredStage_mono (p : Nat) {a d b e : Nat} (hd:0<d) (hle:a*e≤b*d)
    (f : FullFormula) (hf : Provable (anchoredStage p a d) f) :
    Provable (anchoredStage p b e) f := by
  apply derives_replace _ hf
  intro z hz
  rcases hz with hV|hT|hM|rfl
  · exact .axiomOf (Or.inl hV)
  · exact .axiomOf (Or.inr (Or.inl hT))
  · exact .axiomOf (Or.inr (Or.inr (Or.inl hM)))
  · unfold BGrant prefixGrant
    apply guarded_axiom_transport (anchoredStage p b e) (pureGuard cnExp a d) (pureGuard cnExp b e)
    · exact .axiomOf (Or.inr (Or.inl ⟨_,rfl,guard_truth_mono hd hle⟩))
    · exact .axiomOf (Or.inr (Or.inr (Or.inr rfl)))

/-- Actual strictness of the SINGLE-interpreter source theories with the
    optional prime anchor and true bounded facts. This is syntactic strict
    deductive inclusion and a countermodel for the stronger interpreter
    axiom, not a consequence of an assumed general completeness theorem. -/
theorem anchoredStage_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    (∀ f,Provable (anchoredStage p a d) f→Provable (anchoredStage p b e) f) ∧
    ¬Provable (anchoredStage p a d) (BGrant b e) ∧ Provable (anchoredStage p b e) (BGrant b e) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  have hbpos : 0<b := by
    by_contra! hh
    have hb0 : b=0 := by omega
    rw [hb0,zero_mul] at hab
    omega
  obtain ⟨K,hK,hscale⟩ := exists_padding_constant (i:=b) (j:=e) (D:=4) hbpos
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨hcap,hguard,X,hlen,_,hfail⟩ := concrete_rational_guarded_seed p q hpq ha hd he hab hb
  let G : GuardedSeed := ⟨p,fun i=>2^((i+1)^L),hostCap A L,X,hlen,true⟩
  have hcapG : CapAdequate G a d := by
    intro r x
    obtain ⟨D,hD⟩ := all_host_bound G x
    apply (hcap D).mono
    intro i hi hg
    exact hi (nr G r i) (nr G x i) (ATG.CoordinateResourcePrograms.bound_getN (hD i)) hg
  have hsource := actual_upper_source G rfl hp a d hcapG
  have hA := (anchoredStage_models_iff_upperSource (hull G) p a d ha).mpr hsource
  have HV : Satisfies (hull G) V0.Axiom:=fun z hz=>hA z (Or.inl hz)
  have homit := actual_omit_fixedScanner G b e B L q K hq hL hK hscale (fun _=>rfl)
    hguard (fun t _=>hfail t)
  refine ⟨anchoredStage_mono p hd hab.le,?_,.axiomOf (Or.inr (Or.inr (Or.inr rfl)))⟩
  intro hD
  have hB : ∀ n : NEnv (hull G),∀ s : SEnv (hull G),Holds (hull G) n s (BGrant b e) :=
    fun n s=>theorem_sound hD (hull G) hA n s
  exact homit (B_native_fixed_grant (hull G) HV b e hbpos hB _ _ (modCode_valid q hq)
    (fixedEnv G B L q K) (fixedSEnv G B L q))

#print axioms anchoredStage_models_iff_upperSource
#print axioms anchoredStage_mono
#print axioms anchoredStage_strict
end
end ATGPaperIIIInterpreterSchedule
