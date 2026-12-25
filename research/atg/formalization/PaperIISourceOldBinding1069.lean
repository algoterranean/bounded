import PaperIISourceBoundedCoord1069

/-! Exact old reduct environments at finite typed bindings. The numerical
and string witnesses introduced by bound traversal retain the actual
source quotient names. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceOldBinding1069
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceBoundedCoord1069
open ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVLanguage ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def oldModel (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):ATG.TwoSorted.Model:=
  reduct (model U g cl)
def numRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(i:Nat):TRep U g .num:=
  ⟨fun x=>oldNum v (fun j=>(r j).1 x) i,
    by
      have h:=term_rep U g (realizeTerm (baseTerm (v.num i))) (formed_term_closed U g cl _)
        (fun j=>(r j).1) (fun j=>(r j).2)
      simpa only [baseTerm_value,oldNum] using h⟩
def strRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(i:Nat):TRep U g .str:=
  ⟨fun x=>stringVal v (fun j=>(r j).1 x) i,
    by
      have h:=term_rep U g (realizeTerm (stringTerm v i)) (formed_term_closed U g cl _)
        (fun j=>(r j).1) (fun j=>(r j).2)
      simpa only [stringTerm_value] using h⟩
def numEnv (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx):ATG.TwoSorted.NEnv (oldModel U g cl):=
  fun i=>qrep (numRep U g cl v r i).1 (numRep U g cl v r i).2
def strEnv (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx):ATG.TwoSorted.SEnv (oldModel U g cl):=
  fun i=>qrep (strRep U g cl v r i).1 (strRep U g cl v r i).2

theorem numEnv_eval (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(i:Nat):
    numEnv U g cl v r i=ev (model U g cl) (qen r) (realizeTerm (baseTerm (v.num i))):=by
  unfold qen
  rw [term_coord U g cl _ (formed_term_closed U g cl _) _ (fun j=>(r j).2)]
  apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
  exact U.mono (fun x _=>(baseTerm_value _ _).symm) U.whole

theorem strEnv_eval (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(i:Nat):
    strEnv U g cl v r i=ev (model U g cl) (qen r) (realizeTerm (stringTerm v i)):=by
  unfold qen
  rw [term_coord U g cl _ (formed_term_closed U g cl _) _ (fun j=>(r j).2)]
  apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
  exact U.mono (fun x _=>by change stringVal v (fun j=>(r j).1 x) i=_;exact (stringTerm_value v _ i).symm) U.whole

theorem numEnv_bind (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(z:TRep U g .num):
    numEnv U g cl (bindNumber v) (rpush .num z r)=
      ATG.TwoSorted.push (qrep z.1 z.2) (numEnv U g cl v r):=by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
    apply U.mono _ U.whole
    intro x _
    change oldNum (bindNumber v) (fun j=>(rpush .num z r j).1 x) (i+1)=oldNum v (fun j=>(r j).1 x) i
    rw [rpush_env,bind_num]
    rfl

theorem strEnv_bind (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(z:TRep U g .num):
    strEnv U g cl (bindNumber v) (rpush .num z r)=strEnv U g cl v r:=by
  funext i
  apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
  apply U.mono _ U.whole
  intro x _
  change stringVal (bindNumber v) (fun j=>(rpush .num z r j).1 x) i=stringVal v (fun j=>(r j).1 x) i
  rw [rpush_env]
  rfl

#print axioms numEnv_eval
#print axioms strEnv_eval
#print axioms numEnv_bind
#print axioms strEnv_bind
end
end ATG.PaperII.SourceOldBinding1069
