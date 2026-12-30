import HardTransfer2893
import HardGuard2861
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
open Primrec
set_option maxHeartbeats 2000000

def NativeMajorant2901:Prop:=
  ∃(g:Nat→Nat)(G:StandardGraph g),ModelTotal G ∧
    ∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d)

def RawBound2901(g:Nat→Nat):Prop:=
  ∀e d:Nat,1≤d→∃(z:Nat),z<g (Nat.pair e d)∧NumericBad StandardNat StandardNat_PA e d z

theorem rawFailureExists2901(hne:¬PNP.Complexity.PeqNP)(e d:Nat)(hd:1≤d):
    ∃z:Nat,NumericBad StandardNat StandardNat_PA e d z:=by
  have hn:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec:=
    fun hD=>hne ((standard_named_PeqNP (fun _=>0)).mp hD)
  obtain ⟨z,w,hw⟩:=(counterexampleTotalExact2821 StandardNat StandardNat_PA).mpr hn e d
  rcases (counterexampleExact2845 StandardNat StandardNat_PA e d z w).mp hw with h|h
  · apply False.elim (h _)
    exact (std_le2837 1 d).mpr hd
  · exact ⟨z,(badCertExact2845 StandardNat StandardNat_PA e d z).mpr ⟨w,h⟩⟩

-- All finitely many initially indexed clocked machines have some
-- common finite raw counterexample cutoff, with no computational
-- assumption about computing the cutoff uniformly in the index.
theorem finiteRawPatch2901(hne:¬PNP.Complexity.PeqNP)(m:Nat):
    ∃B:Nat,∀e d:Nat,1≤d→Nat.pair e d<m→
      ∃z:Nat,z<B∧NumericBad StandardNat StandardNat_PA e d z:=by
  induction m with
  | zero=>exact ⟨0,by intro e d hd hi;omega⟩
  | succ m ih=>
    obtain ⟨B,hB⟩:=ih
    by_cases hpositive:1≤m.unpair.2
    · obtain ⟨z,hz⟩:=rawFailureExists2901 hne m.unpair.1 m.unpair.2 hpositive
      refine ⟨B+z+1,?_⟩
      intro e d hd hm
      by_cases hi:Nat.pair e d<m
      · obtain ⟨v,hv,hbad⟩:=hB e d hd hi
        exact ⟨v,by omega,hbad⟩
      · have hEq:Nat.pair e d=m:=by omega
        have hp:=congrArg Nat.unpair hEq
        rw [Nat.unpair_pair] at hp
        obtain ⟨he,hde⟩:=Prod.mk.inj hp
        subst e;subst d
        exact ⟨z,by omega,hz⟩
    · refine ⟨B,?_⟩
      intro e d hd hm
      by_cases hi:Nat.pair e d<m
      · exact hB e d hd hi
      · have hEq:Nat.pair e d=m:=by omega
        have hp:=congrArg Nat.unpair hEq
        rw [Nat.unpair_pair] at hp
        exact False.elim (hpositive (congrArg Prod.snd hp ▸ hd))

theorem rawMajorantToNative2901{g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)
    (hraw:RawBound2901 g):NativeMajorant2901:=
  ⟨_,composedGraph2861 G hG,composedGraphTotal2861 G hG,rawCorrectToMajorant2861 G hG hraw⟩

-- Native BDH approximation-rate direction: absence of a PA-total
-- coded majorant forces arbitrarily high indexed real clocked machines
-- to be correct throughout any prespecified PA-total raw window.
theorem infiniteRawWindows2901(hne:¬PNP.Complexity.PeqNP)(no:¬NativeMajorant2901)
    {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)(m:Nat):
    ∃e d:Nat,1≤d∧m≤Nat.pair e d∧
      ∀z:Nat,z<g (Nat.pair e d)→¬NumericBad StandardNat StandardNat_PA e d z:=by
  classical
  by_contra! H
  obtain ⟨B,hB⟩:=finiteRawPatch2901 hne m
  obtain ⟨A,hA⟩:=actual_PR_total_graph (fun n:Nat=>n+B)
    (Primrec.nat_iff.mp (Primrec.nat_add.comp Primrec.id (Primrec.const B)))
  apply no
  let F:=compGraph A G
  apply rawMajorantToNative2901 F (compGraph_total hA hG)
  intro e d hd
  by_cases hi:Nat.pair e d<m
  · obtain ⟨z,hz,hbad⟩:=hB e d hd hi
    exact ⟨z,by change z<g (Nat.pair e d)+B;omega,hbad⟩
  · obtain ⟨z,hz,hbad⟩:=H e d hd (by omega)
    exact ⟨z,by change z<g (Nat.pair e d)+B;omega,hbad⟩

#print axioms rawFailureExists2901
#print axioms finiteRawPatch2901
#print axioms rawMajorantToNative2901
#print axioms infiniteRawWindows2901
end ATG.PAResearch.L2781
