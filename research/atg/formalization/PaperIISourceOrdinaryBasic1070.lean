import PaperIISourceOrdinaryVerifier1069
import PaperIStandardClocked

/-! Ordinary SAT, marked input and positive clock-degree graphs in the
actual source reduct. Only the ordinary V0 premise is used to identify
the old MarkedI view with its bounded formula. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceOrdinaryBasic1070
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.SourceOrdinaryVerifier1069
open ATG.PaperII.ActualOldLanguageReduct1068 ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBase ATG.GrammarVPVSchemes
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
abbrev Bits:=PaperI.Native.Bits
noncomputable section

theorem old_sat_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (F:TRep U g .str):
    OrdinarySatI (oldModel U g cl) (qrep F.1 F.2)↔TypedSAT U g F.1:=by
  constructor
  · rintro ⟨A,hA⟩
    rw [←chooseRep_eq A] at hA
    exact ⟨(chooseRep A).1,(chooseRep A).2,(old_verifier_coord U g cl F (chooseRep A)).mp hA⟩
  · rintro ⟨A,hA,h⟩
    exact ⟨qrep A hA,(old_verifier_coord U g cl F ⟨A,hA⟩).mpr h⟩

def markerBinding:Binding (fun _:Fin 1=>Ty.str) where
  num _:=.zero
  str _:=0
  strType _:=rfl

theorem old_marked_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (H:Satisfies (oldModel U g cl) V0.Axiom)(F:TRep U g .str):
    MarkedI (oldModel U g cl) (qrep F.1 F.2)↔U.mem (fun x=>marked (F.1 x)):=by
  let r:REnv U g (fun _:Fin 1=>Ty.str):=![F]
  have hs:(strEnv U g cl markerBinding r) 0=qrep F.1 F.2:=rfl
  rw [←hs,←markedFormula_semI (oldModel U g cl) H (numEnv U g cl markerBinding r)
    (strEnv U g cl markerBinding r)]
  refine (old_bounded_coord U g cl markedFormula markerBinding r).trans ?_
  have hw (x:Bits): Eval PaperI.NativeFormula.listModel
      (oldNum markerBinding (fun j=>(r j).1 x))
      (oldStr markerBinding (fun j=>(r j).1 x)) markedFormula↔marked (F.1 x):=by
    let V:ATG.StandardV0.stdCanonical.Str:=F.1 x
    have he:=PaperI.PrefixStandard.std_evalI (fun _=>ATG.StandardV0.stdCanonical.zero)
      (fun _=>V) markedFormula
    change Eval ATG.StandardV0.stdCanonical _ _ _↔
      Eval PaperI.NativeFormula.listModel (oldNum markerBinding (fun j=>(r j).1 x))
      (oldStr markerBinding (fun j=>(r j).1 x)) markedFormula at he
    rw [←he,markedFormula_semI _ ATG.StandardV0.std_satisfies_V0]
    change MarkedI ATG.StandardV0.stdCanonical V↔marked (F.1 x)
    rw [PaperI.StandardClocked.std_marked_exact V]
    constructor
    · rintro ⟨raw,h⟩
      change V.val≠[]
      rw [h];simp [PaperI.Native.mark]
    · intro h
      exact ⟨rawOf (F.1 x), (congrArg Subtype.val (marked_raw _ h)).symm⟩
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · exact (hw x).mp hx
  · exact (hw x).mpr hx

theorem old_positive_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (d:TRep U g .num):
    (oldModel U g cl).le (oldModel U g cl).one (qrep d.1 d.2)↔
      U.mem (fun x=>0<d.1 x):=by
  let r:REnv U g (fun _:Fin 1=>Ty.num):=![d]
  let a:CTerm 1 (fun _=>Ty.num) .num:=oT
  let b:CTerm 1 (fun _=>Ty.num) .num:=.var 0
  have h1:ev (model U g cl) (qen r) (realizeTerm a)=(oldModel U g cl).one:=by
    change (model U g cl).applyOp (realizeCode Code.one) (fun j=>ev (model U g cl) (qen r) (Fin.elim0 j))
      =(model U g cl).applyOp (realizeCode Code.one) Fin.elim0
    apply congrArg ((model U g cl).applyOp (realizeCode Code.one));funext j;exact Fin.elim0 j
  have hD:ev (model U g cl) (qen r) (realizeTerm b)=qrep d.1 d.2:=rfl
  rw [←h1,←hD]
  unfold oldModel
  rw [←le_exact]
  change cnSat (model U g cl) (qen r) (fromMatrix (.le a b))↔_
  rw [atom_coord U g cl]
  change U.mem (fun x=>satisfies (fun j=>(r j).1 x) (realizeMatrix (.le a b)))↔_
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · rw [realizeMatrix,eval_le] at hx
    change 1≤d.1 x at hx
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hx
  · rw [realizeMatrix,eval_le]
    change 1≤d.1 x
    exact Nat.succ_le_of_lt hx

#print axioms old_sat_coord
#print axioms old_marked_coord
#print axioms old_positive_coord
end
end ATG.PaperII.SourceOrdinaryBasic1070
