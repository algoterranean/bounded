import PaperIISourceOrdinaryTerminal1070
import PaperIIOrdinaryOldTotal1070
namespace A2998
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal
open ATG.PaperII.PCMIndexedHull
open ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.SourceOrdinaryBasic1070
open ATG.PaperII.SourceOrdinaryValid1070 ATG.PaperII.SourceOrdinaryTerminal1070
open ATG.PaperII.OrdinaryOldTotal1070
open ATG.TwoSorted PaperI.OrdinaryVerifier ATG.GrammarVPVSorted
open ATG.PaperII.SourceV0Comprehension1070 PaperI.ActualDecisionSyntax
abbrev Bits:=PaperI.Native.Bits
noncomputable section
set_option maxHeartbeats 1000000

/-- Reverse to the historical typed coordinate totality, in the same
actual formed source hull with existing CN closure and Covers. Distinct
from any arbitrary U model or an all-semantic-FP expansion. -/
theorem old_to_typed (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)
    (h:OrdinaryTDecI (oldModel U g cl)):TypedTotal U g:=by
  let H:=old_satisfies_V0 U g cl
  obtain ⟨E,d,hpos,hvalid,hquery⟩:=h
  let e:=chooseRep E
  let k:=chooseRep d
  rw [←chooseRep_eq E] at hvalid hquery
  rw [←chooseRep_eq d] at hpos hquery
  have hp:U.mem (fun x=>0<k.1 x):=(old_positive_coord U g cl k).mp hpos
  refine ⟨e.1,k.1,e.2,k.2,(old_valid_coord U g cl hg e).mp hvalid,hp,?_⟩
  intro F hF hmarked
  let f:TRep U g .str:=⟨F,hF⟩
  have hm:MarkedI (oldModel U g cl) (qrep F hF):=
    (old_marked_coord U g cl H f).mpr hmarked
  have hx:=hquery (qrep F hF) hm
  have hs:=old_sat_coord U g cl f
  rcases hx with ⟨ht,hsat⟩|⟨ht,hsat⟩
  · obtain ⟨t,Z,W,hv⟩:=(old_terminal_coord U g cl hg H e f k hp true).mp ht
    exact ⟨t.1,Z.1,W.1,true,t.2,Z.2,W.2,hv,iff_of_true rfl (hs.mp hsat)⟩
  · obtain ⟨t,Z,W,hv⟩:=(old_terminal_coord U g cl hg H e f k hp false).mp ht
    exact ⟨t.1,Z.1,W.1,false,t.2,Z.2,W.2,hv,iff_of_false Bool.false_ne_true (fun hx=>hsat (hs.mpr hx))⟩

theorem old_typed_iff (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g):
    OrdinaryTDecI (oldModel U g cl)↔TypedTotal U g:=by
  refine ⟨old_to_typed U g cl hg,?_⟩
  apply typed_to_ordinary U g cl hg
  intro E F d t Z W b hd hv
  exact (old_terminal_coord U g cl hg (old_satisfies_V0 U g cl) E F d hd b).mpr ⟨t,Z,W,hv⟩

#print axioms old_to_typed
#print axioms old_typed_iff
end
end A2998
