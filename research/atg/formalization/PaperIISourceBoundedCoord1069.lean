import PaperIIActualOldLanguageFormula1068
import PaperIIOldBoundedCompiler

/-! Actual bounded numeric Los transfer on the represented source hull.
Bounded existential witnesses are the actual formed CN minimization code;
no closure under arbitrary polynomially bounded functions is assumed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceBoundedCoord1069
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVLanguage ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def surface : {k:Nat}→{ctx:Fin k→Ty}→BFormula ctx→CNFormula ctx
  | _,_,.atom p=>fromMatrix p
  | _,_,.neg p=>.neg (surface p)
  | _,_,.and p q=>.and (surface p) (surface q)
  | _,_,.ex t p=>.ex .num (.and (fromMatrix (clt (.var 0) (baseTerm (shiftBase t)))) (surface p))

theorem surface_matrix_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(p:CMatrix k ctx)(r:REnv U g ctx):
    Coord U g (fromMatrix p) r↔U.mem (fun x=>satisfies (fun j=>(r j).1 x) (realizeMatrix p)):=
  (coord_exact U g cl (fromMatrix p) r).symm.trans (atom_coord U g cl p r)

theorem rpush_env (U:Large Bits)(g:Nat→Routine)
    {k:Nat}{ctx:Fin k→Ty}(r:REnv U g ctx)(v:TRep U g .num)(x:Bits):
    (fun j=>(rpush .num v r j).1 x)=extend (v.1 x) (fun j=>(r j).1 x):=by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

theorem bound_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(t:Base ctx)(r:REnv U g ctx)(v:TRep U g .num):
    Coord U g (fromMatrix (clt (.var 0) (baseTerm (shiftBase t)))) (rpush .num v r) ↔
      U.mem (fun x=>v.1 x<(t.op.run (fun j=>(r j).1 x):Nat)):=by
  rw [surface_matrix_coord U g cl]
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · rw [rpush_env U g r v x,sat_lt,baseTerm_value,shiftBase_value] at hx
    exact hx
  · rw [rpush_env U g r v x,sat_lt,baseTerm_value,shiftBase_value]
    exact hx

/-- Actual represented witness supplied by the intrinsic bounded
minimization code for the compiled matrix. -/
def witness (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(r:REnv U g ctx)(t:Base ctx)(p:BFormula (prepend ctx)):
    TRep U g .num :=
  ⟨fun x=>(realizeCode (.mini (compile p) t)).run (fun j=>(r j).1 x),
   cl.formed (.mini (compile p) t) _ (fun j=>(r j).2)⟩

theorem witness_exact (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(r:REnv U g ctx)(t:Base ctx)(p:BFormula (prepend ctx))(x:Bits)
    (h:bsat (fun j=>(r j).1 x) (.ex t p)):
    (witness U g cl r t p).1 x<(t.op.run (fun j=>(r j).1 x):Nat) ∧
      bsat (fun j=>(rpush .num (witness U g cl r t p) r j).1 x) p:=by
  let a:Env ctx:=fun j=>(r j).1 x
  let cap:Nat:=t.op.run a
  let test:=fun z:Nat=>satisfies (extend z a) (realizeMatrix (compile p))
  have he:∃ z<cap,test z:=by
    obtain ⟨z,hz,hp⟩:=h
    exact ⟨z,hz,(compile_correct p (extend z a)).mpr hp⟩
  have hl:least cap test<cap:=(least_exists cap test).mpr he
  have hv:test (least cap test):=(least_spec cap test 0).2.1 hl
  have hw:(witness U g cl r t p).1 x=least cap test:=rfl
  rw [rpush_env U g r _ x,hw]
  exact ⟨hl,(compile_correct p (extend (least cap test) a)).mp hv⟩

theorem surface_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(p:BFormula ctx)(r:REnv U g ctx):
    Coord U g (surface p) r↔U.mem (fun x=>bsat (fun j=>(r j).1 x) p):=by
  induction p with
  | atom p=>exact surface_matrix_coord U g cl p r
  | neg p ih=>
    change (¬Coord U g (surface p) r)↔U.mem (fun x=>¬bsat (fun j=>(r j).1 x) p)
    rw [ih,ATG.PaperII.BoundedSearchTransfer.complement_iff]
  | and p q hp hq=>
    change (Coord U g (surface p) r∧Coord U g (surface q) r)↔
      U.mem (fun x=>bsat (fun j=>(r j).1 x) p∧bsat (fun j=>(r j).1 x) q)
    rw [hp,hq]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ h=>h.1) h,U.mono (fun _ h=>h.2) h⟩⟩
  | ex t p ih=>
    change (∃ v:TRep U g .num,
      Coord U g (fromMatrix (clt (.var 0) (baseTerm (shiftBase t)))) (rpush .num v r)∧
      Coord U g (surface p) (rpush .num v r))↔_
    constructor
    · rintro ⟨v,hb,hp⟩
      have hb':=(bound_coord U g cl t r v).mp hb
      have hp':=(ih (rpush .num v r)).mp hp
      apply U.mono _ (U.inter hb' hp')
      intro x hx
      exact ⟨v.1 x,hx.1,(rpush_env U g r v x) ▸ hx.2⟩
    · intro h
      let v:=witness U g cl r t p
      have hv:=U.mono (fun x hx=>witness_exact U g cl r t p x hx) h
      exact ⟨v,(bound_coord U g cl t r v).mpr (U.mono (fun _ hx=>hx.1) hv),
        (ih (rpush .num v r)).mpr (U.mono (fun _ hx=>hx.2) hv)⟩

theorem surface_compiled (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(p:BFormula ctx)(r:REnv U g ctx):
    cnSat (model U g cl) (qen r) (surface p)↔
      cnSat (model U g cl) (qen r) (fromMatrix (compile p)):=by
  rw [coord_exact U g cl,surface_coord U g cl,atom_coord U g cl]
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · exact (compile_correct p _).mpr hx
  · exact (compile_correct p _).mp hx

#print axioms surface_matrix_coord
#print axioms rpush_env
#print axioms bound_coord
#print axioms witness_exact
#print axioms surface_coord
#print axioms surface_compiled
end
end ATG.PaperII.SourceBoundedCoord1069
