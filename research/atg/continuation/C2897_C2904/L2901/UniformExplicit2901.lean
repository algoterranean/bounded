import UniformWindow2901
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Primrec
set_option maxHeartbeats 1000000

-- Explicit finite patch makes the native raw majorant primitive
-- recursive, with standard initial-exception constant B.
theorem uniformExplicitRaw2901(UniformSuccess:Nat→Prop)(a n0:Nat)
    (hne:¬PNP.Complexity.PeqNP)
    (hard:∀n≥n0,¬UniformSuccess n)
    (compiler:∀e d:Nat,1≤d→
      (∀z:Nat,z<rawWindow2901 a (Nat.pair e d)→¬NumericBad StandardNat StandardNat_PA e d z)→
      UniformSuccess (stage2901 (Nat.pair e d))):
    ∃B:Nat,RawBound2901 (fun k=>rawWindow2901 a k+B):=by
  obtain ⟨B,hB⟩:=finiteRawPatch2901 hne n0
  refine ⟨B,?_⟩
  intro e d hd
  by_cases hi:Nat.pair e d<n0
  · obtain ⟨z,hz,hbad⟩:=hB e d hd hi
    exact ⟨z,by change z<rawWindow2901 a (Nat.pair e d)+B;omega,hbad⟩
  · by_contra! H
    have hg:∀z:Nat,z<rawWindow2901 a (Nat.pair e d)→¬NumericBad StandardNat StandardNat_PA e d z:=by
      intro z hz hb
      exact H z (by omega) hb
    exact hard _ (Nat.le_trans (by omega: n0≤Nat.pair e d) (stageCofinal2901 _)) (compiler e d hd hg)

theorem patchedWindowPR2901(a B:Nat):Nat.Primrec (fun k=>rawWindow2901 a k+B):=
  Primrec.nat_iff.mp (nat_add.comp (Primrec.nat_iff.mpr (rawWindowPR2901 a)) (const B))

theorem explicitNativeGuard2901(UniformSuccess:Nat→Prop)(a n0:Nat)
    (hne:¬PNP.Complexity.PeqNP)
    (hard:∀n≥n0,¬UniformSuccess n)
    (compiler:∀e d:Nat,1≤d→
      (∀z:Nat,z<rawWindow2901 a (Nat.pair e d)→¬NumericBad StandardNat StandardNat_PA e d z)→
      UniformSuccess (stage2901 (Nat.pair e d))):
    ∃(B:Nat)(G:StandardGraph (fun k=>rawWindow2901 a k+B))(hG:ModelTotal G),
    ∀e d:Nat,∃k≤composedFun2861 G hG (Nat.pair e d),codedWitness2829 k (e,d):=by
  obtain ⟨B,hB⟩:=uniformExplicitRaw2901 UniformSuccess a n0 hne hard compiler
  obtain ⟨G,hG⟩:=actual_PR_total_graph _ (patchedWindowPR2901 a B)
  exact ⟨B,G,hG,rawCorrectToMajorant2861 G hG hB⟩

#print axioms uniformExplicitRaw2901
#print axioms patchedWindowPR2901
#print axioms explicitNativeGuard2901
end ATG.PAResearch.L2781
