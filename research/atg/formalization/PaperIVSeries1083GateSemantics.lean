import PaperIVSeries1083Gate
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
theorem eval_opAdd (n : NEnv listModel) (S : SEnv listModel) (k x y z c : E) (d : Nat) :
    Eval listModel n S (opAdd k x y z c d) ↔
      let K:=ev n S k d; let X:=ev n S x d; let Y:=ev n S y d; let Z:=ev n S z d; let C:=ev n S c d
      readRow (2*K) C (S 0) 0=false ∧ readRow (2*K) C (S 0) (2*K)=false ∧
        AddLocal (2*K) (readRow (2*K) X (S 0)) (readRow (2*K) Y (S 0)) (readRow (2*K) Z (S 0)) (readRow (2*K) C (S 0)) := by
  rw [opAdd,sub5,eval_subBound]
  have he : subNEnv listModel n S
      (fun i=>(if i=0 then twice k else if i=1 then x else if i=2 then y else if i=3 then z else c) d) =
      numEnv (2*ev n S k d) (ev n S x d) (ev n S y d) (ev n S z d) (ev n S c d) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;>
      simp [subNEnv,numEnv,twice,add,evalTerm,listModel,ev,h0,h1,h2,h3] <;> omega
  rw [he]
  have hloc : Eval listModel (numEnv (2*ev n S k d) (ev n S x d) (ev n S y d) (ev n S z d) (ev n S c d)) (subSEnv listModel S id) addFormula ↔ Eval listModel (numEnv (2*ev n S k d) (ev n S x d) (ev n S y d) (ev n S z d) (ev n S c d)) (fun _=>S 0) addFormula := by
    apply formula_local addFormula (k:=5) (l:=1)
    · simp [addFormula,addRowsF,bitF,xor3F,xorF,majF,iff,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,bit,lt,eq,free,succ,zero,one,mul,add,all,formulaScoped,termScoped]
    · intro i hi; rfl
    · intro i hi
      have he : i=0 := by omega
      simp [subSEnv,he]
  rw [hloc]
  exact add_formula_exact _ _ _ _ _ (S 0)

theorem eval_opLess (n : NEnv listModel) (S : SEnv listModel) (k x y : E) (d : Nat) :
    Eval listModel n S (opLess k x y d) ↔
    val (ev n S k d) (S 0) (ev n S x d) < val (ev n S k d) (S 0) (ev n S y d) := by
  rw [opLess,sub3,eval_subBound]
  let K:=ev n S k d
  let X:=ev n S x d
  let Y:=ev n S y d
  have hh := formula_local (M:=listModel) lessFormula (k:=3) (l:=1)
    (n:=subNEnv listModel n S (fun i=>(if i=0 then twice k else if i=1 then x else y) d))
    (s:=subSEnv listModel S id) (n':=numEnv (2*K) X Y 0 0) (s':=fun _=>S 0)
  have sc : formulaScoped 3 1 lessFormula := by
    simp [lessFormula,lessRowsF,bitF,iff,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.not,bit,lt,eq,
      free,succ,one,mul,add,all,existsN,formulaScoped,termScoped]
  have hn : Agree 3 (subNEnv listModel n S (fun i=>(if i=0 then twice k else if i=1 then x else y) d)) (numEnv (2*K) X Y 0 0) := by
    intro i hi
    have h : i=0∨i=1∨i=2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [subNEnv,numEnv,twice,add,evalTerm,listModel,K,X,Y,ev] <;> omega
  have hs : Agree 1 (subSEnv listModel S id) (fun _=>S 0) := by
    intro i hi
    have he : i=0 := by omega
    simp [subSEnv,he]
  exact (hh sc hn hs).trans ((less_formula_exact _ _ _ _).trans (less_local_exact _ _ _))

theorem eval_opEqual (n : NEnv listModel) (S : SEnv listModel) (k x y : E) (d : Nat) :
    Eval listModel n S (opEqual k x y d) ↔
    val (ev n S k d) (S 0) (ev n S x d) = val (ev n S k d) (S 0) (ev n S y d) := by
  rw [opEqual,sub3,eval_subBound]
  let K:=ev n S k d
  let X:=ev n S x d
  let Y:=ev n S y d
  have sc : formulaScoped 3 1 equalFormula := by
    simp [equalFormula,equalRowsF,bitF,iff,imp,PaperI.NativeFormula.and,bit,lt,eq,
      free,succ,one,mul,add,all,formulaScoped,termScoped]
  have hn : Agree 3 (subNEnv listModel n S (fun i=>(if i=0 then twice k else if i=1 then x else y) d)) (numEnv (2*K) X Y 0 0) := by
    intro i hi
    have h : i=0∨i=1∨i=2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [subNEnv,numEnv,twice,add,evalTerm,listModel,K,X,Y,ev] <;> omega
  have hs : Agree 1 (subSEnv listModel S id) (fun _=>S 0) := by
    intro i hi
    have he : i=0 := by omega
    simp [subSEnv,he]
  exact (formula_local equalFormula sc hn hs).trans ((equal_formula_exact _ _ _ _).trans (value_bits_injective _ _ _).symm)

#print axioms eval_opAdd
#print axioms eval_opLess
#print axioms eval_opEqual
end ATG.PaperIVSeries1083.Gate
