import PaperIPumpingLiteral1072
import TV0ActualPair

/-! Actual semantic meaning of the supplied seven-field literal parse
matrix in any bare V0 model, not just the standard carrier. -/
namespace ATG.PaperIPumpingModelParse1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATG.GrammarTreeBundle ATG.GrammarClosed ATG.GuardedResourcePrograms
open ATG.MonotoneTV0 ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow

def idxM (M : Model) (j k v : M.Num) := pairM M (pairM M j k) v
def pbit (M : Model) (P : M.Str) (j : M.Num) (k : Nat) (v : M.Num) :=
  M.bit (idxM M j (nv M k) v) P
def capM (M : Model) (q n N : M.Num) := M.add (M.add (M.add q n) N) M.one

def Row (M : Model) (q n N : M.Num) (P F T B : M.Str) (j : M.Num) : Prop :=
  let C:=capM M q n N
  ∃ a, M.le a C ∧ ∃ i, M.le i C ∧ ∃ k, M.le k C ∧ ∃ p, M.le p C ∧
  ∃ l, M.le l C ∧ ∃ r, M.le r C ∧ ∃ b, M.le b C ∧
  pbit M P j 0 a ∧ pbit M P j 1 i ∧ pbit M P j 2 k ∧ pbit M P j 3 p ∧
  pbit M P j 4 l ∧ pbit M P j 5 r ∧ pbit M P j 6 b ∧
  strict M a q ∧ strict M i k ∧ M.le k n ∧
  (((b=M.zero ∧ k=suc M i ∧
      ((M.bit i F ∧ M.bit (pairM M a M.one) T) ∨
        (¬M.bit i F ∧ M.bit (pairM M a M.zero) T))) ∨
    (b=M.one ∧ strict M j l ∧ strict M l N ∧ strict M j r ∧ strict M r N ∧ l≠r ∧
      pbit M P l 3 j ∧ pbit M P r 3 j ∧ pbit M P l 1 i ∧ pbit M P r 2 k ∧
      ∃ s,M.le s C ∧ ∃ aL,M.le aL C ∧ ∃ aR,M.le aR C ∧
        pbit M P l 2 s ∧ pbit M P r 1 s ∧ pbit M P l 0 aL ∧ pbit M P r 0 aR ∧
           M.bit (idxM M a aL aR) B)) ∧
    (j=M.zero ∨ strict M p j ∧ pbit M P p 6 M.one ∧ (pbit M P p 4 j ∨ pbit M P p 5 j)))

def Shape (M : Model) (q n N : M.Num) (P : M.Str) : Prop :=
  let C:=capM M q n N
  (∀ j,strict M j N→∀ k,M.le k (nv M 6)→∃ v,M.le v C ∧
    ∀ x,M.le x C→(M.bit (idxM M j k x) P↔x=v)) ∧
  (∀ j,strict M j N→pbit M P j 6 M.zero ∨ pbit M P j 6 M.one)

def Check (M : Model) (q n N : M.Num) (P F T B : M.Str) : Prop :=
  strict M M.zero n ∧ suc M N=M.mul (nv M 2) n ∧ Shape M q n N P ∧
  (pbit M P M.zero 0 M.zero ∧ pbit M P M.zero 1 M.zero ∧ pbit M P M.zero 2 n ∧ pbit M P M.zero 3 M.zero) ∧
  ∀ j,strict M j N→Row M q n N P F T B j

def numEnv (M : Model) (q n N : M.Num) : NEnv M := fun i=>if i=0 then q else if i=1 then n else N
def strEnv (M : Model) (P F T B : M.Str) : SEnv M := fun i=>if i=0 then P else if i=1 then F else if i=2 then T else B

theorem numVal_eq (M : Model) (ns : NEnv M) (ss : SEnv M) (k : Nat) :
    evalTerm M ns ss (num k)=nv M k := by induction k <;> simp_all [num,nv,ATGPaperIIIModEntail.numValue,evalTerm]

set_option maxHeartbeats 3000000 in
theorem parseMatrix_model (M : Model) (HV : Satisfies M V0.Axiom)
    (q n N : M.Num) (P F T B : M.Str) :
    Eval M (numEnv M q n N) (strEnv M P F T B) parseMatrix ↔ Check M q n N P F T B := by
  let A:=basic_facts M HV (fun _=>P)
  have hOne : nv M 1=M.one := nv_one A HV (fun _=>P)
  simp only [parseMatrix,conj,free,lit,add,mul,eq,le,lt,bit,GrammarParseFormula.and,GrammarParseFormula.or,neg,imp,iff,all,ex,allLt,pair,idxE,fp,fb,V0.lt,V0.iffB,Eval]
  simp only [pairT_model,numVal_eq,evalTerm,push,numEnv,strEnv,if_pos,Nat.one_ne_zero,if_false]
  unfold Check Shape Row pbit idxM capM strict suc
  simp only [hOne,show nv M 0=M.zero from rfl,and_true]
  constructor
  · rintro ⟨hn,hN,hs,hb,h0,h1,h2,h3,hr⟩
    refine ⟨hn,hN,⟨?_,?_⟩,⟨h0,h1,h2,h3⟩,?_⟩
    · intro j hj k hk
      obtain ⟨v,hv,h⟩ := hs j hj.1 hj k hk
      exact ⟨v,hv,fun x hx=>⟨(h x hx).1,(h x hx).2⟩⟩
    · intro j hj; exact hb j hj.1 hj
    · intro j hj; exact hr j hj.1 hj
  · rintro ⟨hn,hN,⟨hs,hb⟩,⟨h0,h1,h2,h3⟩,hr⟩
    refine ⟨hn,hN,?_,?_,h0,h1,h2,h3,?_⟩
    · intro j hj hj' k hk
      obtain ⟨v,hv,h⟩ := hs j hj' k hk
      exact ⟨v,hv,fun x hx=>⟨(h x hx).mp,(h x hx).mpr⟩⟩
    · intro j _ hj; exact hb j hj
    · intro j _ hj; exact hr j hj

theorem tree_model (M : Model) (HV : Satisfies M V0.Axiom)
    (q w m e z n : M.Num) (D G W T B P F : M.Str) :
    Eval M (N M q w m e z n) (S M D G W T B P F) tree ↔
      (n=M.zero ∧ e=M.one) ∨ ∃ d,M.le d (M.mul (M.add M.one M.one) n) ∧
        Check M q n d P F T B := by
  simp only [tree,Eval,eval_subBound]
  have hn (d : M.Num) : subNEnv M (push d (N M q w m e z n)) (S M D G W T B P F) treeN =
      numEnv M q n d := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;>
      simp [subNEnv,treeN,N,numEnv,evalTerm,push,h0,h1]
  have hs : subSEnv M (S M D G W T B P F) treeS = strEnv M P F T B := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
      simp [subSEnv,treeS,S,strEnv,h0,h1,h2,Function.comp_def]
  simp only [hn,hs,parseMatrix_model M HV]
  rfl

#print axioms numVal_eq
#print axioms parseMatrix_model
#print axioms tree_model
end ATG.PaperIPumpingModelParse1073
