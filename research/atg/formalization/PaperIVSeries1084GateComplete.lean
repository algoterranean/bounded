import PaperIVSeries1083GateDiv
import PaperIVSeries1083ArenaTopology
import PaperIVSeries1083ArenaDivResult

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
open ATG.PaperIVSeries1083
open ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-- Converse of the exact multiplication formula on arbitrary supplied
    rows: arithmetic equality is not substituted for local verification. -/
theorem eval_mul_local (n:NEnv listModel)(S:SEnv listModel)(k x y z aux:E)(d:Nat):
 Eval listModel n S (opMul k x y z aux d) ↔
 let K:=ev n S k d; let X:=ev n S x d; let Y:=ev n S y d; let Z:=ev n S z d; let A:=ev n S aux d
 MulRowsLocal K X Y A (A+K+1) (A+2*K+1) (S 0) ∧ val K (S 0) Z=val K (S 0) (A+K) :=by
 let K:=ev n S k d
 let X:=ev n S x d
 let Y:=ev n S y d
 let Z:=ev n S z d
 let A:=ev n S aux d
 change (Eval listModel n S (sub6 mulFormula k x y aux (add aux (succ k)) (add aux (succ (twice k))) d) ∧
      Eval listModel n S (opEqual k z (add aux k) d))↔_
 rw [eval_opEqual,sub6,eval_subBound]
 have hn :
    subNEnv listModel n S (fun i=>(if i=0 then k else if i=1 then x else if i=2 then y
      else if i=3 then aux else if i=4 then add aux (succ k) else add aux (succ (twice k))) d) =
      mulEnv K X Y A (A+K+1) (A+2*K+1) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;> by_cases h4:i=4 <;>
      simp [subNEnv,mulEnv,ev,add,succ,one,twice,evalTerm,listModel,K,X,Y,A,h0,h1,h2,h3,h4] <;> omega
 rw [hn]
 have hf : Eval listModel (mulEnv K X Y A (A+K+1) (A+2*K+1)) (subSEnv listModel S id) mulFormula ↔
     Eval listModel (mulEnv K X Y A (A+K+1) (A+2*K+1)) (fun _=>S 0) mulFormula := by
    apply formula_local mulFormula (k:=6) (l:=1)
    · simp [mulFormula,mulRowsF,insertAdd,subBound,addFormula,addRowsF,bitF,xor3F,xorF,majF,
      imp,iff,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,bit,lt,eq,free,
      zero,one,succ,mul,add,all,existsN,formulaScoped,termScoped,subTerm,liftNN,renameTerm]
    · intro i hi; rfl
    · intro i hi
      have h0:i=0 := by omega
      simp [subSEnv,h0]
 rw [hf,mul_formula_exact]
 rfl

theorem eval_div_local (n:NEnv listModel)(S:SEnv listModel)(k x y q r aux:E)(d:Nat)
 (hm:MulRowsLocal (ev n S k d) (ev n S q d) (ev n S y d) (ev n S aux d+1)
   (ev n S aux d+1+ev n S k d+1) (ev n S aux d+1+2*ev n S k d+1) (S 0))
 (he:val (ev n S k d) (S 0) (ev n S aux d)=val (ev n S k d) (S 0) (ev n S aux d+1+ev n S k d))
 (ha:let K:=ev n S k d; let A:=ev n S aux d; let C:=A+3*K+2
   readRow (2*K) C (S 0) 0=false ∧ readRow (2*K) C (S 0) (2*K)=false ∧
    AddLocal (2*K) (readRow (2*K) A (S 0)) (readRow (2*K) (ev n S r d) (S 0))
      (readRow (2*K) (ev n S x d) (S 0)) (readRow (2*K) C (S 0)))
 (hl:val (ev n S k d) (S 0) (ev n S r d)<val (ev n S k d) (S 0) (ev n S y d)):
 Eval listModel n S (opDivMod k x y q r aux d):=by
 change Eval listModel n S (opMul k q y aux (succ aux) d) ∧
    Eval listModel n S (opAdd k aux r x (add aux (succ (succ (add k (twice k))))) d) ∧
    Eval listModel n S (opLess k r y d)
 refine ⟨(eval_mul_local _ _ _ _ _ _ _ _).mpr ⟨hm,he⟩,?_,(eval_opLess _ _ _ _ _ _).mpr hl⟩
 apply (eval_opAdd _ _ _ _ _ _ _ _).mpr
 have hc:ev n S (add aux (succ (succ (add k (twice k))))) d=ev n S aux d+3*ev n S k d+2:=by
   simp [ev,twice,add,succ,one,evalTerm,listModel];omega
 rw [hc]
 exact ha

#print axioms eval_mul_local
#print axioms eval_div_local
end ATG.PaperIVSeries1084
