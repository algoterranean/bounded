import PaperIISourceFiniteEnv1070
/-! Actual old V0 comprehension on the represented source hull.
Every old bounded formula receives its true formed comprehension
witness after restriction to a finite typed list of actual parameters.
No old-language comprehension oracle is assumed. -/
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceV0Comprehension1070
open ATG.TwoSorted
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.LiteralFormulaCoord ATG.PaperII.OldBoundedCompiler
open ATG.PaperII.SourceBoundedCoord1069 ATG.PaperII.SourceFiniteEnv1070
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVBase ATG.GrammarVPVAxiomSchemas
open ATG.StandardV0 ATG.NonstandardStrings
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def compCode (m:Nat)(p:Formula):Code (((m+1)+(m+1))+1) (prepend (mixedCtx m)) .str:=
  .comp (compile (translate (bindNumber (weakenBinding (binding m))) p)) (.sizeVar 0)

def compWitness (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (m:Nat)(p:Formula)(N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(B:TRep U g .num):
    TRep U g .str:=
  let r:=rpush .num B (packed U g m N S)
  ⟨fun x=>(realizeCode (compCode m p)).run (fun j=>(r j).1 x),cl.formed (compCode m p) _ (fun j=>(r j).2)⟩

theorem witness_length (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (m:Nat)(p:Formula)(N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(B:TRep U g .num)(x:Bits):
    ((compWitness U g cl m p N S B).1 x).val.length≤B.1 x:=by
  unfold compWitness compCode
  change ((bits (B.1 x) _).val.length)≤B.1 x
  exact bits_length _ _

theorem witness_bit (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (m:Nat)(p:Formula)(N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(B:TRep U g .num)(x:Bits)(j:Nat)
    (hp:formulaScoped (m+1) (m+1) p):
    rawBit j ((compWitness U g cl m p N S B).1 x).val ↔
      j<B.1 x ∧ Eval stdCanonical (push j (fun i=>(N i).1 x)) (fun i=>(S i).1 x) p:=by
  let r:=packed U g m N S
  let a:Env (mixedCtx m):=fun k=>(r k).1 x
  let v:=binding m
  let t:Base (prepend (mixedCtx m)):=.sizeVar 0
  let b:=translate (bindNumber (weakenBinding v)) p
  change rawBit j ((GrammarVPVSchemes.comp (predicate (realizeMatrix (compile b))) t.op).run
    (fun k=>(rpush .num B r k).1 x)).val ↔_
  rw [eq537,rpush_env U g r B x]
  change (j<B.1 x ∧ satisfies (extend j (extend (B.1 x) a)) (realizeMatrix (compile b))) ↔_
  rw [compile_correct b (extend j (extend (B.1 x) a))]
  unfold b
  rw [translate_exact,bind_num,bind_str,weaken_num,weaken_str]
  have hn:Agree m (oldNum v a) (fun i=>(N i).1 x):=by
    intro i hi
    change oldNum (binding m) (fun k=>(packed U g m N S k).1 x) i=_
    rw [packed_num,Nat.min_eq_left (by omega)]
  have hs:Agree (m+1) (oldStr v a) (fun i=>((S i).1 x).val):=by
    intro i hi
    change (stringVal (binding m) (fun k=>(packed U g m N S k).1 x) i).val=_
    rw [packed_str,Nat.min_eq_left (by omega)]
  have he:=formula_local (M:=PaperI.NativeFormula.listModel) p hp (agree_push hn j) hs
  rw [he]
  exact and_congr_right' (PaperI.PrefixStandard.std_evalI _ _ p).symm

theorem old_comprehension (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    V0.Comprehension (oldModel U g cl):=by
  intro p n s b
  obtain ⟨m,hm⟩:=ATG.TwoSorted.ChoiceHull.formula_has_scope p
  have hscope:formulaScoped (m+1) (m+1) p:=
    ATG.TwoSorted.ChoiceHull.formula_scope_mono p (by omega) (by omega) hm
  let N:Nat→TRep U g .num:=fun i=>chooseRep (n i)
  let S:Nat→TRep U g .str:=fun i=>chooseRep (s i)
  let B:TRep U g .num:=chooseRep b
  let Z:=compWitness U g cl m p N S B
  let z:(oldModel U g cl).Str:=qrep Z.1 Z.2
  have hb:qrep B.1 B.2=b:=chooseRep_eq b
  have hn:qN N=n:=funext (fun i=>chooseRep_eq (n i))
  have hs:qS S=s:=funext (fun i=>chooseRep_eq (s i))
  refine ⟨z,?_,?_⟩
  · have he:=all_old_bounded U g cl (.le (.length 0) (.var 0)) (fun _=>B) (fun _=>Z)
    have hh:U.mem (fun x=>Eval stdCanonical (fun _=>B.1 x) (fun _=>Z.1 x) (.le (.length 0) (.var 0))):=
      U.mono (fun x _=>witness_length U g cl m p N S B x) U.whole
    have h:=he.mpr hh
    change (oldModel U g cl).le ((oldModel U g cl).length z) (qrep B.1 B.2) at h
    rwa [hb] at h
  · intro j hj
    let J:TRep U g .num:=chooseRep j
    have hJ:qrep J.1 J.2=j:=chooseRep_eq j
    let Jb:Nat→TRep U g .num:=fun i=>if i=0 then J else B
    have hlt:=all_old_bounded U g cl (V0.lt (.var 0) (.var 1)) Jb S
    have hbound:U.mem (fun x=>J.1 x<B.1 x):=by
      apply U.mono _ (hlt.mp ?_)
      · intro x hx
        have h: J.1 x≤B.1 x∧J.1 x≠B.1 x:=by simpa [V0.lt,Eval,evalTerm,Jb,stdCanonical] using hx
        exact Nat.lt_iff_le_and_ne.mpr h
      · change (oldModel U g cl).le (qN Jb 0) (qN Jb 1) ∧ qN Jb 0≠qN Jb 1
        simpa [qN,Jb,hJ,hb] using hj
    have hleft:(oldModel U g cl).bit j z↔U.mem (fun x=>rawBit (J.1 x) (Z.1 x).val):=by
      rw [←hJ]
      exact all_old_bounded U g cl (.bit (.var 0) 0) (fun _=>J) (fun _=>Z)
    have hright:Eval (oldModel U g cl) (push j n) s p↔
      U.mem (fun x=>Eval stdCanonical (push (J.1 x) (fun i=>(N i).1 x)) (fun i=>(S i).1 x) p):=by
      have he:=all_old_bounded U g cl p (push J N) S
      have hp:qN (push J N)=push j n:=by
        rw [←hn,←hJ];funext i;cases i<;>rfl
      rw [hp,hs] at he
      have hh:∀ x:Bits, (fun i=>(push J N i).1 x)=push (J.1 x) (fun i=>(N i).1 x):=by
        intro x;funext i;cases i<;>rfl
      simpa only [hh] using he
    rw [hleft,hright]
    constructor <;> intro h
    · exact U.mono (fun x hx=>(witness_bit U g cl m p N S B x (J.1 x) hscope).mp hx |>.2) h
    · exact U.mono (fun x hx=>(witness_bit U g cl m p N S B x (J.1 x) hscope).mpr hx) (U.inter hbound h)

theorem old_satisfies_V0 (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    FullFormula.Satisfies (oldModel U g cl) V0.Axiom:=
  V0.satisfies_base _ (old_basic U g cl) (old_comprehension U g cl)

#print axioms witness_length
#print axioms witness_bit
#print axioms old_comprehension
#print axioms old_satisfies_V0
end
end ATG.PaperII.SourceV0Comprehension1070
