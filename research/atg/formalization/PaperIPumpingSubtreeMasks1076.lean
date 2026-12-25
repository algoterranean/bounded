import PaperIPumpingSubtreeLeaves1076
import PaperIPumpingCountMasks1076
import PaperIPumpingMaskedCardinal1076
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula ATGPaperIIIModEntail
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingPartition1075 ATG.PaperIPumpingParent1075
open ATG.GuardedResourcePrograms ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 2500000

def branchMaskFormula:Formula :=
  .and insideFormula ((fieldF (free 1) (free 0) 6 one 0) 0)
def nonrootMaskFormula:Formula :=
  .and insideFormula (.not (.eq (.var 0) (.var 4)))
def nonrootEnv {M:Model}(C lo hi rt:M.Num):NEnv M := push C (push lo (push hi (fun _=>rt)))

theorem branch_mask_sem (M:Model)(C lo hi r:M.Num)(P:M.Str):
    Eval M (push r (insideEnv M C lo hi)) (fun _=>P) branchMaskFormula↔
      Inside M C P lo hi r∧Field M C P r 6 M.one:=by
  change (_∧_)↔_
  rw [inside_sem M r C lo hi P]
  rfl
theorem nonroot_mask_sem (M:Model)(C lo hi rt r:M.Num)(P:M.Str):
    Eval M (push r (nonrootEnv C lo hi rt)) (fun _=>P) nonrootMaskFormula↔
      Inside M C P lo hi r∧r≠rt:=by
  change (_∧r≠rt)↔_
  rw [show Eval M (push r (nonrootEnv C lo hi rt)) (fun _=>P) insideFormula↔Inside M C P lo hi r from
    by simp only [insideFormula,Inside,nonrootEnv,Span,Field,spanF,fieldF,existsN,le,bit,
      PaperI.NativeFormula.and,free,pbit,idxM,pairE,pairT_model,numeral,evalNatTerm_generic,nv,Eval,evalTerm,push]
       <;> grind]

def duplicateMaskFormula:Formula :=
  let t:=free 0;let N:=free 1
  (or (and (lt t N) (bit t 0)) (existsN N fun r=>and (lt r N) (and (eq t (add N r)) (bit r 0)))) 0

def DuplicateMask (M:Model)(N t:M.Num)(X:M.Str):Prop :=
  (strict M t N∧M.bit t X)∨∃ r,strict M r N∧t=M.add N r∧M.bit r X

theorem duplicate_mask_sem (M:Model)(N t:M.Num)(X:M.Str):
    Eval M (push t (fun _=>N)) (fun _=>X) duplicateMaskFormula↔DuplicateMask M N t X:=by
  simp only [duplicateMaskFormula,DuplicateMask,PaperI.NativeFormula.or,PaperI.NativeFormula.and,existsN,
    eq,lt,bit,add,free,Eval,evalTerm,push,strict]
  grind

def edgeFormula:Formula :=
 let t:=free 0;let v:=free 1;let N:=free 2;let C:=free 3
 (or (and (lt t N) (fieldF C t 4 v 0))
    (existsN N fun r=>and (lt r N) (and (eq t (add N r)) (fieldF C r 5 v 0)))) 0
def Edge (M:Model)(N C t v:M.Num)(P:M.Str):Prop :=
  (strict M t N∧Field M C P t 4 v)∨∃ r,strict M r N∧t=M.add N r∧Field M C P r 5 v
theorem edge_sem (M:Model)(N C t v:M.Num)(P:M.Str):
    Eval M (rectEnv t v (push N (fun _=>C))) (fun _=>P) edgeFormula↔Edge M N C t v P:=by
  simp only [edgeFormula,Edge,PaperI.NativeFormula.or,PaperI.NativeFormula.and,existsN,eq,lt,add,free,
    fieldF,Field,pbit,idxM,le,bit,pairE,pairT_model,numeral,evalNatTerm_generic,nv,Eval,evalTerm,push,rectEnv,strict]
  grind

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem branch_mask_create (N C lo hi:M.Num)(P:M.Str):
    ∃ X:M.Str,M.le (M.length X) N∧∀ r,strict M r N→
      (M.bit r X↔Inside M C P lo hi r∧Field M C P r 6 M.one):=by
  obtain ⟨X,hX,hB⟩:=comprehension_of_satisfies M HV branchMaskFormula (insideEnv M C lo hi) (fun _=>P) N
  exact ⟨X,hX,fun r hr=>(hB r hr).trans (branch_mask_sem M C lo hi r P)⟩

theorem nonroot_mask_create (N C lo hi rt:M.Num)(P:M.Str):
    ∃ X:M.Str,M.le (M.length X) N∧∀ r,strict M r N→(M.bit r X↔Inside M C P lo hi r∧r≠rt):=by
  obtain ⟨X,hX,hB⟩:=comprehension_of_satisfies M HV nonrootMaskFormula (nonrootEnv C lo hi rt) (fun _=>P) N
  exact ⟨X,hX,fun r hr=>(hB r hr).trans (nonroot_mask_sem M C lo hi rt r P)⟩

theorem duplicate_mask_create (N:M.Num)(X:M.Str):
    ∃ Y:M.Str,M.le (M.length Y) (M.add N N) ∧
      (∀ t,strict M t (M.add N N)→(M.bit t Y↔DuplicateMask M N t X))∧
      ∀ i,strict M i N→(M.bit i X↔M.bit i Y)∧(M.bit i X↔M.bit (M.add N i) Y):=by
  obtain ⟨Y,hY,hB⟩:=comprehension_of_satisfies M HV duplicateMaskFormula (fun _=>N) (fun _=>X) (M.add N N)
  have hE (t:M.Num)(ht:strict M t (M.add N N)):M.bit t Y↔DuplicateMask M N t X:=
    (hB t ht).trans (duplicate_mask_sem M N t X)
  refine ⟨Y,hY,hE,?_⟩
  intro i hi
  have hi':strict M i (M.add N N):=strict_le_trans F HV ss _ _ _ hi (F.B8 _ _)
  have hni:strict M (M.add N i) (M.add N N):=add_strict_left F HV ss _ _ _ hi
  constructor
  · refine ⟨fun h=>(hE i hi').mpr (Or.inl ⟨hi,h⟩),?_⟩
    intro h
    rcases (hE i hi').mp h with h|⟨r,hr,he,hB⟩
    · exact h.2
    · exact False.elim (hi.2 (F.B7 _ _ hi.1 (he.symm ▸ F.B8 N r)))
  · refine ⟨fun h=>(hE _ hni).mpr (Or.inr ⟨i,hi,rfl,h⟩),?_⟩
    intro h
    rcases (hE _ hni).mp h with h|⟨r,hr,he,hB⟩
    · exact False.elim (h.1.2 (F.B7 _ _ h.1.1 (F.B8 _ _)))
    · have he':i=r:=add_cancel_left F HV ss _ _ _ he
      exact he'.symm ▸ hB

theorem edge_table_create (N C:M.Num)(P:M.Str):
    ∃ E:M.Str,M.le (M.length E) (M.mul (M.add N N) N)∧
      ∀ t v,strict M t (M.add N N)→strict M v N→(row M N t v E↔Edge M N C t v P):=by
  obtain ⟨E,hE,hB⟩:=rect_emit F HV ss (M.add N N) N (push N (fun _=>C)) (fun _=>P) edgeFormula
  exact ⟨E,hE,fun t v ht hv=>(hB t v ht hv).trans (edge_sem M N C t v P)⟩

#print axioms branch_mask_sem
#print axioms nonroot_mask_sem
#print axioms duplicate_mask_sem
#print axioms edge_sem
#print axioms branch_mask_create
#print axioms nonroot_mask_create
#print axioms duplicate_mask_create
#print axioms edge_table_create
end
end ATG.PaperIPumpingCardinal1076
