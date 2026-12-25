import TV0ActualMCVP
import PaperIIICNBarePow

namespace ATGPaperIIIMCVPDNF
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula ATG.GuardedResourcePrograms

def twice (a : E) : E := mul a (numeral 2)
def evenM (M : Model) (z : M.Num) := M.mul z (nv M 2)
def oddM (M : Model) (z : M.Num) := suc M (evenM M z)

def call3 (p : Formula) (z u x : E) : P := fun d =>
  subBound (fun i=>if i=0 then z d else if i=1 then u d else if i=2 then x d
    else free (i-2) d) id p

def gateMatrix : Formula :=
  (existsN (free 2) fun z=>existsN (free 1) fun x=>
    and (lt x (free 1)) (eq (free 0) (pairE (succ (twice z)) x))) 0

def edgeMatrix (A O : Formula) : Formula :=
  (existsN (free 2) fun z=>existsN (free 1) fun u=>existsN (free 1) fun x=>
    and (lt u (free 1)) (and (lt x (free 1))
      (or (and (eq (free 0) (pairE (pairE (twice z) u) x)) (call3 A z u x))
          (and (eq (free 0) (pairE (pairE (succ (twice z)) u) x)) (call3 O z u x))))) 0

/-- Formulas A & O have first 3 free numeric slots stage, old wire,
    new wire; the tail is the unchanged ambient n (n0=g,n1=r). -/
def Edge (M : Model) (p : Formula) (n : NEnv M) (s : SEnv M) (z u x : M.Num) : Prop :=
  Eval M (push z (push u (push x n))) s p

theorem call3_exact (M : Model) (p : Formula) (n : NEnv M) (s : SEnv M) (k z u x : M.Num) :
    Eval M (push x (push u (push z (push k n)))) s
      (call3 p (fun d=>.var (d-1)) (fun d=>.var (d-2)) (fun _=>.var 0) 3) ↔ Edge M p n s z u x := by
  -- The first two arguments must refer to the selected z,u in their order.
  unfold call3 Edge
  rw [eval_subBound]
  have h : subNEnv M (push x (push u (push z (push k n)))) s
      (fun i=>if i=0 then .var (3-1) else if i=1 then .var (3-2) else if i=2 then .var 0
        else free (i-2) 3)=push z (push u (push x n)) := by
    funext i
    rcases i with _|i
    · rfl
    rcases i with _|i
    · rfl
    rcases i with _|i
    · rfl
    simp [subNEnv,free,push,evalTerm]
    rw [Nat.add_comm 3 i]
    -- closed by rewrite
  rw [h]
  rfl

theorem gate_sem (M : Model) (n : NEnv M) (s : SEnv M) (k : M.Num) :
    Eval M (push k n) s gateMatrix ↔
      ∃ z,M.le z (n 1) ∧ ∃ x,strict M x (n 0) ∧ k=pairM M (oddM M z) x := by
  simp only [gateMatrix,existsN,PaperI.NativeFormula.and,lt,eq,free,pairE,twice,succ,one,mul,numeral,
    Eval,evalTerm,push,pairT_model,evalNatTerm_generic,oddM,evenM,suc]
  exact ⟨fun ⟨z,hz,x,_,hx,he⟩=>⟨z,hz,x,hx,he⟩,fun ⟨z,hz,x,hx,he⟩=>⟨z,hz,x,hx.1,hx,he⟩⟩

theorem edge_sem (M : Model) (A O : Formula) (n : NEnv M) (s : SEnv M) (k : M.Num) :
    Eval M (push k n) s (edgeMatrix A O) ↔
    ∃ z,M.le z (n 1) ∧ ∃ u,strict M u (n 0) ∧ ∃ x,strict M x (n 0) ∧
      ((k=pairM M (pairM M (evenM M z) u) x ∧ Edge M A n s z u x) ∨
       (k=pairM M (pairM M (oddM M z) u) x ∧ Edge M O n s z u x)) := by
  simp only [edgeMatrix,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,lt,eq,free,pairE,
    twice,succ,one,mul,numeral,Eval,evalTerm,push,pairT_model,evalNatTerm_generic,evenM,oddM,suc]
  constructor
  · rintro ⟨z,hz,u,_,x,_,hu,hx,h⟩
    refine ⟨z,hz,u,hu,x,hx,?_⟩
    rcases h with ⟨he,ha⟩|⟨he,ho⟩
    · exact Or.inl ⟨he,(call3_exact M A n s k z u x).mp ha⟩
    · exact Or.inr ⟨he,(call3_exact M O n s k z u x).mp ho⟩
  · rintro ⟨z,hz,u,hu,x,hx,h⟩
    refine ⟨z,hz,u,hu.1,x,hx.1,hu,hx,?_⟩
    rcases h with ⟨he,ha⟩|⟨he,ho⟩
    · exact Or.inl ⟨he,(call3_exact M A n s k z u x).mpr ha⟩
    · exact Or.inr ⟨he,(call3_exact M O n s k z u x).mpr ho⟩

end ATGPaperIIIMCVPDNF
#print axioms ATGPaperIIIMCVPDNF.call3_exact
#print axioms ATGPaperIIIMCVPDNF.gate_sem
#print axioms ATGPaperIIIMCVPDNF.edge_sem
