import PaperIIActualPCMModel1070
import PaperIISourceOrdinaryBasic1070
import PaperIISourceOrdinaryValid1070
/-! Exact assembly of the old-language TDec positive model.
The only local input is the transfer of a supplied genuine terminal and
clock graph. Validity, raw SAT, markers, degree positivity, and actual PCM
source witnesses are already exact, and no unrestricted existential
coordinate identification is made. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.OrdinaryOldTotal1070
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.PCMIndexedHull
open ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.SourceOrdinaryBasic1070
open ATG.PaperII.SourceOrdinaryValid1070 ATG.PaperII.SourceV0Comprehension1070
open ATG.GrammarVPVSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def TerminalTransfer (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):Prop:=
  ∀ (E F:TRep U g .str)(d t:TRep U g .num)(Z W:TRep U g .str)(b:Bool),
    U.mem (fun x=>0<d.1 x) →
    U.mem (fun x=>typedVerdict (E.1 x) (d.1 x) (F.1 x) (t.1 x) (Z.1 x) (W.1 x) b) →
    ClockedTerminalI (oldModel U g cl) b (qrep E.1 E.2) (qrep F.1 F.2) (qrep d.1 d.2)

theorem typed_to_ordinary (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)
    (hterm:TerminalTransfer U g cl)(h:TypedTotal U g):
    OrdinaryTDecI (oldModel U g cl):=by
  let H:=old_satisfies_V0 U g cl
  obtain ⟨E,d,hE,hd,hV,hpos,hquery⟩:=h
  let e:TRep U g .str:=⟨E,hE⟩
  let k:TRep U g .num:=⟨d,hd⟩
  refine ⟨qrep E hE,qrep d hd,(old_positive_coord U g cl k).mpr hpos,
    (old_valid_coord U g cl hg e).mpr hV,?_⟩
  intro V hV
  let F:=chooseRep V
  rw [←chooseRep_eq V] at hV ⊢
  have hm:U.mem (fun x=>marked (F.1 x)):=(old_marked_coord U g cl H F).mp hV
  obtain ⟨t,Z,W,b,ht,hZ,hW,hv,hb⟩:=hquery F.1 F.2 hm
  have hc:=hterm e F k ⟨t,ht⟩ ⟨Z,hZ⟩ ⟨W,hW⟩ b hpos hv
  have hs:=old_sat_coord U g cl F
  cases b
  · exact Or.inr ⟨hc,fun H=>Bool.false_ne_true (hb.mpr (hs.mp H))⟩
  · exact Or.inl ⟨hc,hs.mpr (hb.mp rfl)⟩

theorem typed_to_literal (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)
    (hterm:TerminalTransfer U g cl)(h:TypedTotal U g)
    (n:NEnv (oldModel U g cl))(s:SEnv (oldModel U g cl)):
    Holds (oldModel U g cl) n s OrdinaryTDecFormula:=
  (OrdinaryTDecFormula_sem _ (old_satisfies_V0 U g cl) n s).mpr
    (typed_to_ordinary U g cl hg hterm h)

#print axioms typed_to_ordinary
#print axioms typed_to_literal
end
end ATG.PaperII.OrdinaryOldTotal1070
