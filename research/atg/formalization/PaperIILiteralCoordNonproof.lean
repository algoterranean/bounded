import PaperIILiteralFormulaCoord
/-! The generic consequence of actual coordinate realization in the
literal textbook VPV proof calculus. -/
namespace ATG.PaperII.LiteralCoordNonproof
open ATG.PaperII ATG.PaperII.SourceModel
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVTextbookTheory
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVTextbookLK2

theorem literal_nonproof_of_coord (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (cl : CNClosed U g) (p : CNFormula EmptyCtx)
    (hp : Coord U g p (fun j=>Fin.elim0 j)) : ¬Provable LiteralVPV (.neg p) := by
  intro h
  have htrue:= (coord_exact U g cl p (fun j=>Fin.elim0 j)).mpr hp
  have hfalse:=literal_proof_sound U g cl (.neg p) h
  have he:(qen (fun j : Fin 0=>Fin.elim0 j : REnv U g EmptyCtx))=(fun j=>Fin.elim0 j):=funext (fun j=>Fin.elim0 j)
  rw [he] at htrue
  exact (cn_neg (model U g cl) (fun j=>Fin.elim0 j) p).mp hfalse htrue

#print axioms literal_nonproof_of_coord
end ATG.PaperII.LiteralCoordNonproof
