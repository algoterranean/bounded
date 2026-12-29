import PaperIISourceOldBounded1069
import PaperIIFormedValidName
import PaperIISourceOrdinaryBasic1070

/-! Isolated actual old static-code coordinate transfer. The physical
rank/code representation compiler remains a separate prerequisite. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace PaperI.Seven.NativePhysicalStatic2441
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.ActualOldLanguageReduct1068 ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.TypedNativeTotal
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVSchemes
open ATG.TwoSorted
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.ActualDecisionSyntax
abbrev Bits:=PaperI.Native.Bits
noncomputable section

abbrev VC:=prepend (prepend (fun _:Fin 2=>Ty.str))
def binding:Binding VC where
  num i:=.sizeVar (if i=0 then 0 else 1)
  str i:=if i=0 then 2 else 3
  strType i:=by by_cases h:i=0 <;> simp only [h,if_true,if_false] <;> rfl

def env (U:Large Bits)(g:Nat→Routine)(q b:TRep U g .num)(E R:TRep U g .str):REnv U g VC:=
  rpush .num q (rpush .num b (![E,R]:REnv U g (fun _:Fin 2=>Ty.str)))

theorem static_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (q b:TRep U g .num)(E R:TRep U g .str):
    Eval (oldModel U g cl) (fun i=>if i=0 then qrep q.1 q.2 else qrep b.1 b.2)
      (fun i=>if i=0 then qrep E.1 E.2 else qrep R.1 R.2) (staticFormula .decision)↔
    U.mem (fun x=>Eval listModel (bodyEnv (q.1 x) (b.1 x))
      (fun i=>if i=0 then (E.1 x).val else (R.1 x).val) (staticFormula .decision)):=by
  let r:=env U g q b E R
  have hn:numEnv U g cl binding r=fun i=>if i=0 then qrep q.1 q.2 else qrep b.1 b.2:=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · rw [if_neg h]
      apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
      apply U.mono _ U.whole
      intro x _
      change oldNum binding (fun j=>(r j).1 x) i=b.1 x
      unfold oldNum
      rw [show binding.num i=.sizeVar 1 by simp [binding,h]]
      rfl
  have hs:strEnv U g cl binding r=fun i=>if i=0 then qrep E.1 E.2 else qrep R.1 R.2:=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · rw [if_neg h]
      apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
      apply U.mono _ U.whole
      intro x _
      change stringVal binding (fun j=>(r j).1 x) i=R.1 x
      rw [FormedTerminalNames.stringVal_at binding _ i 3 (by simp [binding,h]) rfl]
      rfl
  have heN (x:Bits):oldNum binding (fun j=>(r j).1 x)=bodyEnv (q.1 x) (b.1 x):=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · unfold oldNum bodyEnv
      rw [show binding.num i=.sizeVar 1 by simp [binding,h],if_neg h]
      rfl
  have heS (x:Bits):oldStr binding (fun j=>(r j).1 x)=fun i=>if i=0 then (E.1 x).val else (R.1 x).val:=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · unfold oldStr
      rw [FormedTerminalNames.stringVal_at binding _ i 3 (by simp [binding,h]) rfl,if_neg h]
      rfl
  rw [←hn,←hs]
  refine (old_bounded_coord U g cl (staticFormula .decision) binding r).trans ?_
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · simpa only [heN,heS] using hx
  · simpa only [heN,heS] using hx


/-- The exact old ValidDecCodeI follows from physically represented
static rank/code fields, with no hypothesized target-model validity. -/
theorem old_valid_of_physical (U : Large Bits)(g : Nat → Routine)(cl : CNClosed U g)
    (q b : TRep U g .num)(E R : TRep U g .str)
    (h:U.mem (fun x=>Eval listModel (bodyEnv (q.1 x) (b.1 x))
      (fun i=>if i=0 then (E.1 x).val else (R.1 x).val) (staticFormula .decision))) :
    ValidDecCodeI (oldModel U g cl) (qrep E.1 E.2) := by
  exact ⟨qrep q.1 q.2,qrep b.1 b.2,qrep R.1 R.2,(static_coord U g cl q b E R).mpr h⟩

#print axioms static_coord
#print axioms old_valid_of_physical
end
end PaperI.Seven.NativePhysicalStatic2441
