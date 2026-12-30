import PaperIRankFormula
import PaperILiveProof
namespace ATG.PAResearch.NativeBinder3189
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.Native
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def liftN(f:Nat→Nat):Nat→Nat
  | 0=>0
  | i+1=>f i+1
def renameNterm(f:Nat→Nat):NTerm→NTerm
  | .var i=>.var (f i)
  | .zero=>.zero | .one=>.one | .length j=>.length j
  | .add a b=>.add (renameNterm f a) (renameNterm f b)
  | .mul a b=>.mul (renameNterm f a) (renameNterm f b)
def renameNformula(f:Nat→Nat):Formula→Formula
  | .falsum=>.falsum | .truth=>.truth
  | .eq a b=>.eq (renameNterm f a) (renameNterm f b)
  | .strEq i j=>.strEq i j
  | .le a b=>.le (renameNterm f a) (renameNterm f b)
  | .bit a j=>.bit (renameNterm f a) j
  | .not p=>.not (renameNformula f p)
  | .and p q=>.and (renameNformula f p) (renameNformula f q)
  | .or p q=>.or (renameNformula f p) (renameNformula f q)
  | .implies p q=>.implies (renameNformula f p) (renameNformula f q)
  | .allLE t p=>.allLE (renameNterm f t) (renameNformula (liftN f) p)
  | .someLE t p=>.someLE (renameNterm f t) (renameNformula (liftN f) p)

theorem termRename3189(M:Model)(f:Nat→Nat)(n:NEnv M)(s:SEnv M)(t:NTerm):
    evalTerm M n s (renameNterm f t)=evalTerm M (n∘f) s t:=by
  induction t <;> simp_all [renameNterm,evalTerm,Function.comp_def]

theorem formulaRename3189(M:Model)(f:Nat→Nat)(n:NEnv M)(s:SEnv M)(p:Formula):
    Eval M n s (renameNformula f p)↔Eval M (n∘f) s p:=by
  induction p generalizing f n with
  | allLE t p ih =>
    simp only [renameNformula,Eval,termRename3189]
    apply forall_congr';intro x
    apply imp_congr Iff.rfl
    have he:(push x n)∘liftN f=push x (n∘f):=by funext i;cases i<;>rfl
    exact (ih (liftN f) (push x n)).trans (he ▸ Iff.rfl)
  | someLE t p ih =>
    simp only [renameNformula,Eval,termRename3189]
    apply exists_congr;intro x
    apply and_congr Iff.rfl
    have he:(push x n)∘liftN f=push x (n∘f):=by funext i;cases i<;>rfl
    exact (ih (liftN f) (push x n)).trans (he ▸ Iff.rfl)
  | _ => simp_all [renameNformula,Eval,termRename3189]

-- With row i as bound-variable 0, q,b,n,T occupy free 1..4.
-- The source local checker used i=free 4. Rename capture-free.
def bindRow3189(i:Nat):Nat:=if i=4 then 0 else i+1
theorem bindShape3189:
    renameNformula bindRow3189 (dynShape .decision (free 4) 0)=dynShape .decision (fun e=>.var (e-1)) 1:=by rfl
theorem bindStep3189:
    renameNformula bindRow3189 (dynStep .decision (free 4) 0)=dynStep .decision (fun e=>.var (e-1)) 1:=by rfl
#print axioms termRename3189
#print axioms formulaRename3189
#print axioms bindShape3189
#print axioms bindStep3189
end ATG.PAResearch.NativeBinder3189
