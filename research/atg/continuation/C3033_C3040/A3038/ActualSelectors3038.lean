import OpenFlatten3038
namespace A3038
open A3014 A3022 A3030
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.PCMIndexedHull
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open ATG.BinaryPVFOL ATG.BinaryPVFormation
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1000000

def CommonSelectorTheory (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g):Prop:=
  ∀ {n:Nat}(p:SOpen n),(∀ S:Family,ValidFamily S→∀ x:Args n,holdsStd S x p)→
    ∀ x:Env (model U g C) n,holdsH U g C H x p

theorem actual_ious_all_valid (io:IOUS V FP H)(cook:ConcreteStrictCook)(hQ:Cobham qNumerical):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g)(hg:Covers P.g)(Q:Code 5),
      (∀ x,evalCode Q x=qNumerical x) ∧
      FullOpen (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BareSharp (model P.U P.g (actualClosed P.U P.g cl)) ∧
      TFNPTheory (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BHTheory (model P.U P.g (actualClosed P.U P.g cl)) ∧
      ModelD P.U P.g hg (actualClosed P.U P.g cl) Q ∧
      (∃ S:HFamily P.U P.g,HValid P.U P.g S) ∧
      ∀ S:HFamily P.U P.g,HValid P.U P.g S→
          CommonSelectorTheory P.U P.g (actualClosed P.U P.g cl) S:=by
  obtain ⟨P,cl,hg,Q,hQe,hs,ho,hbare,ht,hbh,hD⟩:=ious_positive_TFNP io cook hQ
  let C:=actualClosed P.U P.g cl
  exact ⟨P,cl,hg,Q,hQe,ho,hbare,ht,hbh,hD,actual_selector_exists P.U P.g C hs,
    fun S hS _n p hp x=>all_valid_open P.U P.g C S hS p hp x⟩

#print axioms actual_ious_all_valid
end
end A3038
