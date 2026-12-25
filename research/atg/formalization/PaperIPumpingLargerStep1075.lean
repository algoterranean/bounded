import PaperIPumpingLargerFields1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def Leaf (M : Model) (C : M.Num) (P : M.Str) (j : M.Num) : Prop :=
  Field M C P j 6 M.zero
def Fork (M : Model) (C N : M.Num) (P : M.Str) (j i k l r s : M.Num) : Prop :=
  Field M C P j 6 M.one∧Span M C P j i k∧
  Field M C P j 4 l∧Field M C P j 5 r∧strict M l N∧strict M r N∧Field M C P l 2 s
def Larger (M : Model) (C N : M.Num) (P : M.Str) (j v : M.Num) : Prop :=
  (Leaf M C P j∧v=j)∨∃ i k l r s,Fork M C N P j i k l r s∧
    ((M.le (M.add i k) (M.add s s)∧v=l)∨(¬M.le (M.add i k) (M.add s s)∧v=r))

def fieldF (C j : E) (k : Nat) (v : E) (P : Nat) : PaperI.NativeFormula.P :=
  PaperI.NativeFormula.and (le v C) (bit (pairE (pairE j (numeral k)) v) P)
def spanF (C j i k : E) (P : Nat) : PaperI.NativeFormula.P :=
  PaperI.NativeFormula.and (fieldF C j 1 i P) (fieldF C j 2 k P)
def forkF (C N j i k l r s : E) : PaperI.NativeFormula.P :=
  PaperI.NativeFormula.and (fieldF C j 6 one 0) (PaperI.NativeFormula.and (spanF C j i k 0)
    (PaperI.NativeFormula.and (fieldF C j 4 l 0) (PaperI.NativeFormula.and (fieldF C j 5 r 0)
      (PaperI.NativeFormula.and (lt l N) (PaperI.NativeFormula.and (lt r N) (fieldF C l 2 s 0))))))
def largerFormula : Formula :=
  (PaperI.NativeFormula.or (PaperI.NativeFormula.and (fieldF (free 2) (free 0) 6 zero 0) (eq (free 1) (free 0)))
    (existsN (free 2) fun i=>existsN (free 2) fun k=>existsN (free 2) fun l=>existsN (free 2) fun r=>existsN (free 2) fun s=>
      PaperI.NativeFormula.and (forkF (free 2) (free 3) (free 0) i k l r s)
        (PaperI.NativeFormula.or
          (PaperI.NativeFormula.and (le (add i k) (add s s)) (eq (free 1) l))
          (PaperI.NativeFormula.and (PaperI.NativeFormula.not (le (add i k) (add s s))) (eq (free 1) r))))) 0

theorem larger_sem (M : Model) (j v C N : M.Num) (P : M.Str) :
    Eval M (rectEnv j v (pairEnv C N)) (fun _=>P) largerFormula↔Larger M C N P j v := by
  simp only [largerFormula,fieldF,spanF,forkF,Larger,Leaf,Field,Fork,Span,pbit,idxM,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,existsN,le,lt,eq,bit,
    pairE,pairT_model,numeral,evalNatTerm_generic,nv,free,add,one,zero,Eval,evalTerm,push,pairEnv,rectEnv,
    if_true,if_false,Nat.one_ne_zero,strict]
  constructor
  · rintro (h|⟨i,_,k,_,l,_,r,_,s,_,hFork,hChoice⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,k,l,r,s,hFork,hChoice⟩
  · rintro (h|⟨i,k,l,r,s,hFork,hChoice⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hFork.2.1.1.1,k,hFork.2.1.2.1,
        l,hFork.2.2.1.1,r,hFork.2.2.2.1.1,s,hFork.2.2.2.2.2.2.1,hFork,hChoice⟩

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (H : Check M q n N P W T B)
include H

theorem leaf_or_fork {j : M.Num} (hj:strict M j N) :
    Leaf M (capM M q n N) P j∨
    ∃ i k l r s,Fork M (capM M q n N) N P j i k l r s∧
      strict M j l∧strict M j r∧l≠r∧
      Span M (capM M q n N) P l i s∧Span M (capM M q n N) P r s k∧
      Field M (capM M q n N) P l 3 j∧Field M (capM M q n N) P r 3 j := by
  obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr,b,hb,hA,hI,hK,hP,hL,hR,hB,haQ,hIK,hKN,hBranch,_⟩:=H.2.2.2.2 j hj
  rcases hBranch with ⟨he,_,_⟩|⟨he,hjL,hLN,hjR,hRN,hNe,hLP,hRP,hLI,hRK,s,hs,aL,haL,aR,haR,hLS,hRS,hLA,hRA,hBin⟩
  · subst b;exact Or.inl ⟨hb,hB⟩
  · subst b
    exact Or.inr ⟨i,k,l,r,s,⟨⟨hb,hB⟩,⟨⟨hi,hI⟩,⟨hk,hK⟩⟩,⟨hl,hL⟩,⟨hr,hR⟩,hLN,hRN,hs,hLS⟩,
      hjL,hjR,hNe,⟨⟨hi,hLI⟩,⟨hs,hLS⟩⟩,⟨⟨hs,hRS⟩,⟨hk,hRK⟩⟩,⟨le_trans F HV S _ _ _ hj.1 (span_bounds M HV S q n N).2.2,hLP⟩,
      ⟨le_trans F HV S _ _ _ hj.1 (span_bounds M HV S q n N).2.2,hRP⟩⟩

theorem larger_total {j : M.Num} (hj:strict M j N) :
    ∃ v,strict M v N∧Larger M (capM M q n N) N P j v := by
  rcases leaf_or_fork F HV S H hj with hLeaf|⟨i,k,l,r,s,hFork,_⟩
  · exact ⟨j,hj,Or.inl ⟨hLeaf,rfl⟩⟩
  · by_cases he:M.le (M.add i k) (M.add s s)
    · exact ⟨l,hFork.2.2.2.2.1,Or.inr ⟨i,k,l,r,s,hFork,Or.inl ⟨he,rfl⟩⟩⟩
    · exact ⟨r,hFork.2.2.2.2.2.1,Or.inr ⟨i,k,l,r,s,hFork,Or.inr ⟨he,rfl⟩⟩⟩

theorem larger_unique {j v w : M.Num} (hj:strict M j N)
    (hV:Larger M (capM M q n N) N P j v) (hW:Larger M (capM M q n N) N P j w) : v=w := by
  rcases hV with ⟨hL,rfl⟩|⟨i,k,l,r,s,hF,hV⟩
  · rcases hW with ⟨_,rfl⟩|⟨i,k,l,r,s,hF,hW⟩
    · rfl
    · exact False.elim ((one_positive F HV S).2 (field_unique' F HV S H hj 6 (by decide) hL hF.1))
  · rcases hW with ⟨hL,rfl⟩|⟨i',k',l',r',s',hF',hW⟩
    · exact False.elim ((one_positive F HV S).2 (field_unique' F HV S H hj 6 (by decide) hL hF.1))
    · have heI:=field_unique' F HV S H hj 1 (by decide) hF.2.1.1 hF'.2.1.1
      have heK:=field_unique' F HV S H hj 2 (by decide) hF.2.1.2 hF'.2.1.2
      have heL:=field_unique' F HV S H hj 4 (by decide) hF.2.2.1 hF'.2.2.1
      have heR:=field_unique' F HV S H hj 5 (by decide) hF.2.2.2.1 hF'.2.2.2.1
      subst i';subst k';subst l';subst r'
      have heS:=field_unique' F HV S H hF.2.2.2.2.1 2 (by decide) hF.2.2.2.2.2.2 hF'.2.2.2.2.2.2
      subst s'
      rcases hV with ⟨hL,rfl⟩|⟨hR,rfl⟩ <;> rcases hW with ⟨hL',rfl⟩|⟨hR',rfl⟩
      · rfl
      · exact False.elim (hR' hL)
      · exact False.elim (hR hL')
      · rfl

theorem larger_graph :
    ∃ D : M.Str,M.le (M.length D) (M.mul N N)∧
      ∀ j v,strict M j N→strict M v N→
        (row M N j v D↔Larger M (capM M q n N) N P j v) := by
  obtain ⟨D,hL,hRows⟩:=rect_emit F HV S N N (pairEnv (capM M q n N) N) (fun _=>P) largerFormula
  exact ⟨D,hL,fun j v hj hv=>(hRows _ _ hj hv).trans (larger_sem _ _ _ _ _ _)⟩

#print axioms larger_sem
#print axioms leaf_or_fork
#print axioms larger_total
#print axioms larger_unique
#print axioms larger_graph
end
end ATG.PaperIPumpingLarger1075
