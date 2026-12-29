import PaperIISourceClockedCoord1070
import PaperIISourceOrdinaryBasic1070
import PaperIISourceMarkerClosure
import PaperIISourceUnaryClosure

/-! Isolated exact physical terminal-record equivalence before the
separate q/b/rank name production closure has replayed. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace PaperI.Seven.NativePhysicalTerminal2441
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.SourceClockedCoord1070 ATG.PaperII.SourceOrdinaryBasic1070
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.MarkedTypedBridge ATG.PaperII.TypedNativeTotal
open ATG.GrammarVPVSorted
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.ClockedTerminal PaperI.TerminalAmbient
open PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
abbrev Bits := PaperI.Native.Bits

theorem clocked_record_internal (M:Model)(H:Satisfies M V0.Axiom)
    (E F Z W:M.Str)(q b n t d:M.Num)(v:Bool):
    ClockedRecord M E F q b n t d Z W v↔
      Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord v) ∧
      d≠M.zero ∧ Eval M (clockNums M n t d) (fun _=>W) clockFormula:=by
  let S:SEnv M:=fun _=>E
  let BF:=basic_facts M H S
  have h2:nv M 2=M.add M.one M.one:=by
    change M.add (M.add M.zero M.one) M.one=_
    rw [zero_add BF H S]
  have hn:subNEnv M (nc q b n t d) (sc E Z F W) csN=clockNums M n t d:=by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;>
      simp [subNEnv,csN,nc,nTuple,clockNums,ATG.TwoSorted.evalTerm,h0,h1,h2]
  have hs:subSEnv M (sc E Z F W) csS=fun _=>W:=by
    funext i
    simp [subSEnv,csS,sc]
  unfold ClockedRecord clockedRecord
  simp only [Eval,prefix_scope,eval_subBound,hn,hs]
  rfl

def nRep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(F:TRep U g .str):TRep U g .num:=
  ⟨fun x=>(rawOf (F.1 x)).length,
    SourceUnaryClosure.length_rep U g hg _ ((marker_closed U g hg).stripRep _ F.2)⟩


/-- The actual physical terminal and clock coordinate records yield
the exact old literal ClockedTerminalI, with represented numerical
names and certificate words explicitly retained. -/
theorem terminal_of_physical_coords (U : Large Bits)(g : Nat → Routine)(cl : CNClosed U g)
    (H : Satisfies (oldModel U g cl) V0.Axiom)
    (E F Z W : TRep U g .str)(q b n t d : TRep U g .num)(v : Bool)
    (h : U.mem (fun x => ClockedRecord listModel (E.1 x).val (F.1 x).val
      (q.1 x) (b.1 x) (n.1 x) (t.1 x) (d.1 x) (Z.1 x).val (W.1 x).val v)) :
    ClockedTerminalI (oldModel U g cl) v (qrep E.1 E.2) (qrep F.1 F.2) (qrep d.1 d.2) := by
  have hr := (clocked_coord U g cl q b n t d E Z F W v).mpr h
  obtain ⟨ht,_,hw⟩ := (clocked_record_internal _ H _ _ _ _ _ _ _ _ _ _).mp hr
  exact ⟨qrep t.1 t.2,qrep q.1 q.2,qrep b.1 b.2,qrep n.1 n.2,qrep Z.1 Z.2,qrep W.1 W.2,ht,hw⟩

#print axioms clocked_record_internal
#print axioms nRep
#print axioms terminal_of_physical_coords
end
end PaperI.Seven.NativePhysicalTerminal2441
