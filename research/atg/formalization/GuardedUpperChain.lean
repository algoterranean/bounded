import GuardedUpperSource
import GuardedPureChain

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.StandardV0 Filter
open ATGPaperIIIModTheory ATGPaperIIIModEntail ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent
noncomputable section

def guardedNativeGrant (b e q : Nat) : FullFormula :=
  .implies (.bounded (pureGuard cnExp b e)) (nativeOnly q)

/-- Actual strict-scale obstruction in one literal old-language theory:
all separately fixed prime-power anchor grants, all true bounded facts,
all smaller legal fixed native prefix grants, yet larger source-prime
distinct native modular grant is false in its actual generated model. -/
theorem upper_scale_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬ Provable (upperSource p a d) (guardedNativeGrant b e q) ∧
    ¬ Provable (upperSource p a d) (.not (guardedNativeGrant b e q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  let H:=hostCap A L
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨hcap,hguard,X,hlen,hXr,hfail⟩ := concrete_rational_guarded_seed p q hpq ha hd he hab hb
  let G : GuardedSeed := ⟨p,fun i=>2^((i+1)^L),H,X,hlen,true⟩
  have hcapG : CapAdequate G a d := by
    intro r x
    obtain ⟨D,hD⟩ := all_host_bound G x
    apply (hcap D).mono
    intro i hi hg
    exact hi (nr G r i) (nr G x i) (ATG.CoordinateResourcePrograms.bound_getN (hD i)) hg
  have hsource : Satisfies (hull G) (upperSource p a d) :=
    actual_upper_source G rfl hp a d hcapG
  have homit := actual_omit_guardedModGrant G b e B L q hq hL (fun _=>rfl)
    hguard (fun t _=>hfail t)
  constructor
  · apply countermodel_nonproof _ hsource (targetEnv G B L q) (fun _=>inputStr G)
    intro h
    apply homit
    intro hg
    exact (nativeOnly_iff _ (actual_satisfies_V0 G) q hq _ _).mp (h hg)
  · apply countermodel_nonproof _ (standard_upper_source p a d hp) (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩)
    intro hneg
    exact hneg (std_guardedNative b e q hq _ _)

#print axioms upper_scale_independence
end
end ATG.GuardedResourcePrograms
