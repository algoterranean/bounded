import PaperIPumpingFullGrammar1074
import PaperIPumpingUniformReverse1074

/-! Exact literal grammar bundle and width/projection environment joining.
The physical width/grammar witness and terminal/binary table witness
are matched on the same D,G,q,w,m rather than merely standard-equivalent
grammar descriptions. -/
namespace ATG.PaperIPumpingGrammarJoin1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GrammarClosed ATG.GrammarBundle ATG.GrammarPhysicalRows
open ATG.GrammarRuleProjection ATG.GrammarWholeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATG.PaperIPumpingFullGrammar1074 ATG.PaperIPumpingFields1074
open ATG.PaperIPumpingRaw1074 ATG.PaperIPumpingRuleRows1074
open ATG.PaperIPumpingRecord1074 ATG.PaperIPumpingRawExact1074 ATG.GuardedResourcePrograms
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingTables1073
open ATG.PaperIPumpingUniformReverse1074
set_option maxHeartbeats 1500000

def fullNEnv (M:Model)(q w m e z:M.Num):NEnv M:=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then m else if i=3 then e else z
def fullSEnv (M:Model)(D G W:M.Str):SEnv M:=
  fun i=>if i=0 then D else if i=1 then G else W
def projNEnv (M:Model)(q w m:M.Num):NEnv M:=
  fun i=>if i=0 then q else if i=1 then w else m
def projSEnv (M:Model)(D G T B:M.Str):SEnv M:=
  fun i=>if i=0 then D else if i=1 then G else if i=2 then T else B

/-- Exact same old two-sorted formula in an arbitrary structure.
This is the general version of the substitution calculation previously
checked only for the standard grammar semantics. -/
theorem valid_join_iff (M:Model)(q w m e z:M.Num)(D G W T B:M.Str):
    Valid M q w m e z D G W T B ↔
    Eval M (fullNEnv M q w m e z) (fullSEnv M D G W) fullGrammarMatrix ∧
    Eval M (projNEnv M q w m) (projSEnv M D G T B) projectionMatrix := by
  simp only [Valid,grammar,Eval,eval_subBound]
  have hn1 : subNEnv M (N M q w m e z z) (S M D G W T B B B) gramN =
      fullNEnv M q w m e z:=by
    funext i
    by_cases hi:i ≤ 3
    · have h:i=0∨i=1∨i=2∨i=3:=by omega
      rcases h with rfl|rfl|rfl|rfl <;>rfl
    · have h0:i ≠ 0:=by omega
      have h1:i ≠ 1:=by omega
      have h2:i ≠ 2:=by omega
      have h3:i ≠ 3:=by omega
      simp [subNEnv,N,fullNEnv,gramN,hi,h0,h1,h2,h3,evalTerm]
  have hs1 : subSEnv M (S M D G W T B B B) gramS=fullSEnv M D G W:=by
    funext i
    by_cases hi:i ≤ 1
    · have h:i=0∨i=1:=by omega
      rcases h with rfl|rfl <;>rfl
    · have h0:i ≠ 0:=by omega
      have h1:i ≠ 1:=by omega
      simp [subSEnv,S,fullSEnv,gramS,hi,h0,h1,Function.comp_def]
  have hn2 : subNEnv M (N M q w m e z z) (S M D G W T B B B) projN=
      projNEnv M q w m:=by
    funext i
    by_cases hi:i ≤ 1
    · have h:i=0∨i=1:=by omega
      rcases h with rfl|rfl <;>rfl
    · have h0:i ≠ 0:=by omega
      have h1:i ≠ 1:=by omega
      simp [subNEnv,N,projNEnv,projN,hi,h0,h1,evalTerm]
  have hs2 : subSEnv M (S M D G W T B B B) projS=projSEnv M D G T B:=by
    funext i
    by_cases hi:i ≤ 2
    · have h:i=0∨i=1∨i=2:=by omega
      rcases h with rfl|rfl|rfl <;>rfl
    · have h0:i ≠ 0:=by omega
      have h1:i ≠ 1:=by omega
      have h2:i ≠ 2:=by omega
      simp [subSEnv,S,projSEnv,projS,h0,h1,h2,Function.comp_def]
  rw [hn1,hs1,hn2,hs2]

theorem physical_width_extract (M:Model)(q w m e z:M.Num)(D G W:M.Str):
    Eval M (fullNEnv M q w m e z) (fullSEnv M D G W) fullGrammarMatrix  → 
    Eval M (fun i=>if i=0 then q else if i=1 then w else z) (fun _=>W)
      ATG.GrammarWidth.widthMatrix := by
  simp only [fullGrammarMatrix,Eval,eval_subBound]
  have hn : subNEnv M (fullNEnv M q w m e z) (fullSEnv M D G W)
      (args (.var 0) (.var 1) (.var 4) (.var 4)) =
        (fun i=>if i=0 then q else if i=1 then w else z):=by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;>
      simp [subNEnv,args,fullNEnv,evalTerm,h0,h1,h2]
  have hs : subSEnv M (fullSEnv M D G W) (fun _=>2)=(fun _=>W):=rfl
  rw [hn,hs]
  exact And.left

/-- Independent projection constructor interface: the physical grammar
and exact rule tables are those already constructed by prior modules.
No assertion that an arbitrary unrelated projection has these bits. -/
def ProjectionMaker (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M):Prop :=
  ∀ (J q w z:M.Num)(D G T B:M.Str),
    M.le M.one J  →  q=suc M J  →  Rel M cnExp ss w z  →  strict M q z  → 
    M.length G=suc M (startM M q w (rows M J))  → 
    FieldSem M ss D J q w z  →  RawSem M D G J q w  → 
    (∀ a t,M.bit (pairM M a t) T↔termRule M a t)  → 
    (∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c)  → 
    Eval M (projNEnv M q w (rows M J)) (projSEnv M D G T B) projectionMatrix

theorem uniform_grammar_from_projection (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
    (HP:ProjectionMaker M HV ss):UniformGrammar M:=by
  intro J hJ
  obtain ⟨q,w,z,D,G,W,hq,hpow,hw,hz,hG,hD,hRaw,hFull⟩:=fullGrammar_create M HV ss J hJ
  obtain ⟨T,B,hT,hB⟩:=rule_tables_create M HV ss J hJ
  have hProj:=HP J q w z D G T B hJ hq hpow hz hG hD hRaw hT hB
  have hValid:Valid M q w (rows M J) M.zero z D G W T B:=
    (valid_join_iff M q w (rows M J) M.zero z D G W T B).mpr ⟨hFull,hProj⟩
  subst q
  exact ⟨w,rows M J,M.zero,z,D,G,W,T,B,hValid,hT,hB⟩

#print axioms valid_join_iff
#print axioms physical_width_extract
#print axioms uniform_grammar_from_projection
end ATG.PaperIPumpingGrammarJoin1075
