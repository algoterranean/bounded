import SVLanguage3030
import AliasStrict3030
namespace A3030
open A3014 A3022
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.FullBoundedTransfer2446
open ATG.PaperII.PCMIndexedHull ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1500000

def SVTheory (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C):Prop:=
  ∀ {n:Nat}(p:SVOpen n),(∀ x,svStandard x p)→
    ∀ x:Env (model U g C) n,svHolds U g C hs x p

def SVModelD (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(C:BClosed U g)(hs:StrictAgreement U g C)
    (s:SVSymbol 5):Prop:=
  ∃ E u:BCar U g,∀ F c:BCar U g,
    F≠bqrep (fun _=>0) (constZero U g hg)→
    ∃ z:BCar U g,svFunc U g C hs s ![E,u,F,c,z]=bqrep (fun _=>1) (constOne U g hg)

theorem sv_model_D_exact (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(C:BClosed U g)(hs:StrictAgreement U g C)
    (s:SVSymbol 5)(Q:Code 5)(h:∀ x,s.f x=evalCode Q x):
    SVModelD U g hg C hs s↔ModelD U g hg C Q:=by
  unfold SVModelD ModelD
  simp only [sv_func_matches_code U g C hs s Q h]

/-- All three expansions simultaneously use one original actual IO-US
    source carrier. In particular D is not changed by graph names or
    Boolean existential axioms. NP=coNP is absent. -/
theorem ious_positive_all_sv (io:IOUS V FP H)(cook:ConcreteStrictCook)(hQ:Cobham qNumerical):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g)(hg:Covers P.g)
      (hs:StrictAgreement P.U P.g (actualClosed P.U P.g cl))(Q:Code 5),
      (∀ x,evalCode Q x=qNumerical x) ∧
      FullOpen (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BareSharp (model P.U P.g (actualClosed P.U P.g cl)) ∧
      TFNPTheory (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BHTheory (model P.U P.g (actualClosed P.U P.g cl)) ∧
      SVTheory P.U P.g (actualClosed P.U P.g cl) hs ∧
      SVModelD P.U P.g hg (actualClosed P.U P.g cl) hs (cobhamSV qNumerical hQ):=by
  obtain ⟨P,cl,hg,Q,hQe,hs,ho,hbare,ht,hbh,hD⟩:=ious_positive_TFNP io cook hQ
  let C:=actualClosed P.U P.g cl
  have he:∀ x,(cobhamSV qNumerical hQ).f x=evalCode Q x:=fun x=>
    (cobhamSV_exact qNumerical hQ x).trans (hQe x).symm
  exact ⟨P,cl,hg,hs,Q,hQe,ho,hbare,ht,hbh,
    fun p h=>sv_universal_open P.U P.g C hs p h,
    (sv_model_D_exact P.U P.g hg C hs _ Q he).mpr hD⟩

#print axioms sv_model_D_exact
#print axioms ious_positive_all_sv
end
end A3030
