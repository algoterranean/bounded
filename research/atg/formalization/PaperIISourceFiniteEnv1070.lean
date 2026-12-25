import PaperIISourceOldBounded1069
import ChoiceHull
import PaperIPrefixStandard

/-! Arbitrary old numerical and string environments on the actual formed
source reduct can be restricted to a genuine finite typed binding. This
carries bounded-coordinate transfer to all formulas without an assumed
universal oracle or unrestricted string Łoś theorem. -/
set_option maxHeartbeats 1200000
namespace ATG.PaperII.SourceFiniteEnv1070
open ATG.TwoSorted
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceOldBinding1069
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVBoundedCompiler
open ATG.StandardV0
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def mixedCtx (m:Nat):Fin ((m+1)+(m+1))→Ty:=fun i=>if i.val<m+1 then .num else .str
def numIndex (m i:Nat):Fin ((m+1)+(m+1)):=⟨min i m,by have:=Nat.min_le_right i m;omega⟩
def strIndex (m i:Nat):Fin ((m+1)+(m+1)):=⟨m+1+min i m,by have:=Nat.min_le_right i m;omega⟩
theorem num_type (m i:Nat):mixedCtx m (numIndex m i)=.num:=by
  simp [mixedCtx,numIndex,show min i m<m+1 by have:=Nat.min_le_right i m;omega]
theorem str_type (m i:Nat):mixedCtx m (strIndex m i)=.str:=by
  simp [mixedCtx,strIndex,show ¬m+1+min i m<m+1 by omega]
def binding (m:Nat):Binding (mixedCtx m) where
  num i:=.sizeVar (numIndex m i)
  str i:=strIndex m i
  strType i:=str_type m i

def packed (U:Large Bits)(g:Nat→Routine)(m:Nat)
    (N:Nat→TRep U g .num)(S:Nat→TRep U g .str):REnv U g (mixedCtx m):=
  fun i=>if h:i.val<m+1 then (by simp [mixedCtx,h]:Ty.num=mixedCtx m i) ▸ N i.val
    else (by simp [mixedCtx,h]:Ty.str=mixedCtx m i) ▸ S (i.val-(m+1))

theorem castRep_size {U:Large Bits}{g:Nat→Routine}{s t:Ty}(h:s=t)
    (a:TRep U g s)(x:Bits):size t ((h ▸ a : TRep U g t).1 x)=size s (a.1 x):=by
  cases h;rfl
theorem castRep_round {U:Large Bits}{g:Nat→Routine}{s t:Ty}(h:s=t)(he:t=s)
    (a:TRep U g s)(x:Bits):(he ▸ ((h ▸ a : TRep U g t).1 x) : Car s)=a.1 x:=by
  cases h;rfl

theorem packed_num (U:Large Bits)(g:Nat→Routine)(m:Nat)
    (N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(i:Nat)(x:Bits):
    oldNum (binding m) (fun j=>(packed U g m N S j).1 x) i=(N (min i m)).1 x:=by
  unfold oldNum binding Base.op
  change size (mixedCtx m (numIndex m i)) ((packed U g m N S (numIndex m i)).1 x)=_
  unfold packed
  have h:(numIndex m i).val<m+1:=by simp [numIndex]
  rw [dif_pos h]
  rw [castRep_size]
  rfl

theorem packed_str (U:Large Bits)(g:Nat→Routine)(m:Nat)
    (N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(i:Nat)(x:Bits):
    stringVal (binding m) (fun j=>(packed U g m N S j).1 x) i=(S (min i m)).1 x:=by
  unfold stringVal
  change ((str_type m i) ▸ (packed U g m N S (strIndex m i)).1 x : Car .str)=_
  unfold packed
  have h:¬(strIndex m i).val<m+1:=by simp [strIndex]
  rw [dif_neg h]
  have he:(strIndex m i).val-(m+1)=min i m:=by simp [strIndex]
  rw [he]
  exact castRep_round _ _ _ _

theorem packed_numEnv (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(m:Nat)
    (N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(i:Nat):
    numEnv U g cl (binding m) (packed U g m N S) i=
      qrep (N (min i m)).1 (N (min i m)).2:=by
  apply (qrep_eq _ _ _ _).mpr
  exact U.mono (fun x _=>packed_num U g m N S i x) U.whole

theorem packed_strEnv (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(m:Nat)
    (N:Nat→TRep U g .num)(S:Nat→TRep U g .str)(i:Nat):
    strEnv U g cl (binding m) (packed U g m N S) i=
      qrep (S (min i m)).1 (S (min i m)).2:=by
  apply (qrep_eq _ _ _ _).mpr
  exact U.mono (fun x _=>packed_str U g m N S i x) U.whole

def qN {U:Large Bits}{g:Nat→Routine}(N:Nat→TRep U g .num):Nat→TCar U g .num:=
  fun i=>qrep (N i).1 (N i).2
def qS {U:Large Bits}{g:Nat→Routine}(S:Nat→TRep U g .str):Nat→TCar U g .str:=
  fun i=>qrep (S i).1 (S i).2

theorem all_old_bounded (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (p:Formula)(N:Nat→TRep U g .num)(S:Nat→TRep U g .str):
    Eval (oldModel U g cl) (qN N) (qS S) p↔
      U.mem (fun x=>Eval stdCanonical (fun i=>(N i).1 x) (fun i=>(S i).1 x) p):=by
  obtain ⟨m,hm⟩:=ATG.TwoSorted.ChoiceHull.formula_has_scope p
  have hn:Agree m (qN N) (numEnv U g cl (binding m) (packed U g m N S)):=by
    intro i hi
    rw [packed_numEnv,Nat.min_eq_left (by omega)]
    rfl
  have hs:Agree m (qS S) (strEnv U g cl (binding m) (packed U g m N S)):=by
    intro i hi
    rw [packed_strEnv,Nat.min_eq_left (by omega)]
    rfl
  rw [formula_local p hm hn hs,old_bounded_coord]
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · apply (PaperI.PrefixStandard.std_evalI _ _ p).mpr
    apply (formula_local (M:=PaperI.NativeFormula.listModel) p hm
      (n:=oldNum (binding m) (fun j=>(packed U g m N S j).1 x))
      (n':=fun i=>(N i).1 x) (s:=oldStr (binding m) (fun j=>(packed U g m N S j).1 x))
      (s':=fun i=>(S i).1 x |>.val) ?_ ?_).mp hx
    · intro i hi;rw [packed_num,Nat.min_eq_left (by omega)]
    · intro i hi;change (stringVal (binding m) (fun j=>(packed U g m N S j).1 x) i).val=_
      rw [packed_str,Nat.min_eq_left (by omega)]
  · have hh:=(PaperI.PrefixStandard.std_evalI _ _ p).mp hx
    apply (formula_local (M:=PaperI.NativeFormula.listModel) p hm
      (n:=oldNum (binding m) (fun j=>(packed U g m N S j).1 x))
      (n':=fun i=>(N i).1 x) (s:=oldStr (binding m) (fun j=>(packed U g m N S j).1 x))
      (s':=fun i=>((S i).1 x).val) ?_ ?_).mpr hh
    · intro i hi;rw [packed_num,Nat.min_eq_left (by omega)]
    · intro i hi;change (stringVal (binding m) (fun j=>(packed U g m N S j).1 x) i).val=_
      rw [packed_str,Nat.min_eq_left (by omega)]

theorem all_old_bounded_env (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (p:Formula)(n:NEnv (oldModel U g cl))(s:SEnv (oldModel U g cl)):
    Eval (oldModel U g cl) n s p↔
      U.mem (fun x=>Eval stdCanonical (fun i=>(chooseRep (n i)).1 x) (fun i=>(chooseRep (s i)).1 x) p):=by
  have hn:qN (fun i=>chooseRep (n i))=n:=funext (fun i=>chooseRep_eq (n i))
  have hs:qS (fun i=>chooseRep (s i))=s:=funext (fun i=>chooseRep_eq (s i))
  simpa only [hn,hs] using all_old_bounded U g cl p (fun i=>chooseRep (n i)) (fun i=>chooseRep (s i))

theorem old_basic (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (p:Formula)(hp:p∈V0.basic):UniversalTruth (oldModel U g cl) p:=by
  intro n s
  apply (all_old_bounded_env U g cl p n s).mpr
  exact U.mono (fun x _=>std_satisfies_V0 (.bounded p) (.basicOf hp) _ _) U.whole

#print axioms packed_num
#print axioms packed_str
#print axioms packed_numEnv
#print axioms packed_strEnv
#print axioms all_old_bounded
#print axioms all_old_bounded_env
#print axioms old_basic
end
end ATG.PaperII.SourceFiniteEnv1070
