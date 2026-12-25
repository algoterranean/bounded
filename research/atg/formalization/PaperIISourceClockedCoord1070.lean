import PaperIISourceOldBounded1069
import PaperIIFormedTerminalNames

/-! Exact coordinate interpretation of the literal old clocked certificate
checker on arbitrary supplied represented q,b,n,t,d and E,F,Z,W. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceClockedCoord1070
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVSchemes
open ATG.TwoSorted
open PaperI.NativeFormula PaperI.ClockedTerminal PaperI.TerminalAmbient
abbrev Bits:=PaperI.Native.Bits
noncomputable section

abbrev CC:=prepend (prepend (prepend (prepend (prepend (fun _:Fin 4=>Ty.str)))))
def binding:Binding CC where
  num i:=.sizeVar (if i=4 then 4 else if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)
  str i:=if i=3 then 8 else if i=0 then 5 else if i=1 then 6 else 7
  strType i:=by
    by_cases h3:i=3 <;> by_cases h0:i=0 <;> by_cases h1:i=1 <;>
      simp only [h3,h0,h1,if_true,if_false] <;> rfl

def env (U:Large Bits)(g:Nat→Routine)(q b n t d:TRep U g .num)(E Z F W:TRep U g .str):REnv U g CC:=
  rpush .num q (rpush .num b (rpush .num n (rpush .num t (rpush .num d
    (![E,Z,F,W]:REnv U g (fun _:Fin 4=>Ty.str))))))

theorem clocked_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (q b n t d:TRep U g .num)(E Z F W:TRep U g .str)(v:Bool):
    ClockedRecord (oldModel U g cl) (qrep E.1 E.2) (qrep F.1 F.2)
      (qrep q.1 q.2) (qrep b.1 b.2) (qrep n.1 n.2) (qrep t.1 t.2) (qrep d.1 d.2)
      (qrep Z.1 Z.2) (qrep W.1 W.2) v↔
    U.mem (fun x=>ClockedRecord listModel (E.1 x).val (F.1 x).val
      (q.1 x) (b.1 x) (n.1 x) (t.1 x) (d.1 x) (Z.1 x).val (W.1 x).val v):=by
  let r:=env U g q b n t d E Z F W
  have hn:numEnv U g cl binding r=nc (qrep q.1 q.2) (qrep b.1 b.2)
      (qrep n.1 n.2) (qrep t.1 t.2) (qrep d.1 d.2):=by
    funext i
    by_cases h4:i=4
    · subst i;rfl
    by_cases h0:i=0
    · subst i;rfl
    by_cases h1:i=1
    · subst i;rfl
    by_cases h2:i=2
    · subst i;rfl
    simp only [nc,nTuple,h4,h0,h1,h2,if_false]
    apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
    apply U.mono _ U.whole
    intro x _
    change oldNum binding (fun j=>(r j).1 x) i=t.1 x
    unfold oldNum
    rw [show binding.num i=.sizeVar 3 by simp [binding,h4,h0,h1,h2]]
    rfl
  have hs:strEnv U g cl binding r=sc (qrep E.1 E.2) (qrep Z.1 Z.2)
      (qrep F.1 F.2) (qrep W.1 W.2):=by
    funext i
    by_cases h3:i=3
    · subst i;rfl
    by_cases h0:i=0
    · subst i;rfl
    by_cases h1:i=1
    · subst i;rfl
    simp only [sc,sTuple,h3,h0,h1,if_false]
    apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
    apply U.mono _ U.whole
    intro x _
    change stringVal binding (fun j=>(r j).1 x) i=F.1 x
    rw [FormedTerminalNames.stringVal_at binding _ i 7 (by simp [binding,h3,h0,h1]) rfl]
    rfl
  have heN (x:Bits):oldNum binding (fun j=>(r j).1 x)=nc (q.1 x) (b.1 x) (n.1 x) (t.1 x) (d.1 x):=by
    funext i
    by_cases h4:i=4
    · subst i;rfl
    by_cases h0:i=0
    · subst i;rfl
    by_cases h1:i=1
    · subst i;rfl
    by_cases h2:i=2
    · subst i;rfl
    unfold oldNum nc nTuple
    rw [show binding.num i=.sizeVar 3 by simp [binding,h4,h0,h1,h2]]
    simp only [h4,h0,h1,h2,if_false]
    rfl
  have heS (x:Bits):oldStr binding (fun j=>(r j).1 x)=sc (E.1 x).val (Z.1 x).val (F.1 x).val (W.1 x).val:=by
    funext i
    by_cases h3:i=3
    · subst i;rfl
    by_cases h0:i=0
    · subst i;rfl
    by_cases h1:i=1
    · subst i;rfl
    unfold oldStr sc sTuple
    rw [FormedTerminalNames.stringVal_at binding _ i 7 (by simp [binding,h3,h0,h1]) rfl]
    simp only [h3,h0,h1,if_false]
    rfl
  unfold ClockedRecord
  rw [←hn,←hs]
  refine (old_bounded_coord U g cl (clockedRecord v) binding r).trans ?_
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · simpa only [heN,heS] using hx
  · simpa only [heN,heS] using hx

#print axioms clocked_coord
end
end ATG.PaperII.SourceClockedCoord1070
