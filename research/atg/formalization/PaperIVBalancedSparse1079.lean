import PaperIVBalancedRows1079

/-! Genuine literal old-language sparse input promise: at most three
distinct coordinates per row and at most three equations per coordinate.
The point/rank witness transport holds under this exact same input
predicate, without an oracle for deciding incidence. -/
namespace ATG.PaperIVBalanced1079
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax

def neP (a b : E) : P := PaperI.NativeFormula.not (eq a b)
def distinct4 (a b c d : E) : P :=
  and (neP a b) (and (neP a c) (and (neP a d) (and (neP b c) (and (neP b d) (neP c d)))))

def occursInRow (r k i : E) : P :=
  existsN (numeral 2) fun slot=>existsN r fun j=>
    or (bit (coefficient r k slot i j) 0) (bit (coefficient r k slot j i) 0)

def rowWidth : Formula :=
  let r:=free 0
  let m:=free 1
  (all m fun k=>imp (lt k m)
    (all r fun a=>all r fun b=>all r fun c=>all r fun d=>
      imp (distinct4 a b c d) (PaperI.NativeFormula.not
        (and (occursInRow r k a) (and (occursInRow r k b)
          (and (occursInRow r k c) (occursInRow r k d))))))) 0

def coordinateDegree : Formula :=
  let r:=free 0
  let m:=free 1
  (all r fun i=>all m fun a=>all m fun b=>all m fun c=>all m fun d=>
    imp (and (and (lt a m) (and (lt b m) (and (lt c m) (lt d m)))) (distinct4 a b c d))
      (PaperI.NativeFormula.not (and (occursInRow r a i) (and (occursInRow r b i)
        (and (occursInRow r c i) (occursInRow r d i)))))) 0

def sparseInput : Formula := .and rowWidth coordinateDegree
def sparseVectorSpec : Formula := .and sparseInput vectorSpec
def sparseRankSpec : Formula := .and sparseInput rankSpec
def sparseVectorOnly : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec))
def sparseRankOnly : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec))

theorem sparseInput_independent (M : Model) (n : NEnv M) (I Z W : M.Str) :
    Eval M n (fun i=>if i=0 then I else Z) sparseInput ↔
      Eval M n (fun i=>if i=0 then I else W) sparseInput := by
  simp [sparseInput,rowWidth,coordinateDegree,distinct4,neP,occursInRow,coefficient,dim,all,
    existsN,free,bit,eq,le,lt,imp,PaperI.NativeFormula.not,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic]

theorem sparseRankOnly_iff_sparseVectorOnly (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s sparseRankOnly ↔ Holds M n s sparseVectorOnly := by
  have hs (W : M.Str) : subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=
      (fun i=>if i=0 then s 0 else W) := by
    funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec) at hW
    rw [eval_subBound,hs W] at hW
    have hrank : Holds M n s rankOnly := by
      refine ⟨W,?_⟩
      change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rankSpec)
      rw [eval_subBound,hs W]
      exact hW.2
    obtain ⟨Z,hZ⟩:=(rankOnly_iff_vectorOnly M HV n s).mp hrank
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hZ
    rw [eval_subBound,hs Z] at hZ
    refine ⟨Z,?_⟩
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec)
    rw [eval_subBound,hs Z]
    exact ⟨(sparseInput_independent M n (s 0) Z W).mpr hW.1,hZ⟩
  · rintro ⟨Z,hZ⟩
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseVectorSpec) at hZ
    rw [eval_subBound,hs Z] at hZ
    have hvec : Holds M n s vectorOnly := by
      refine ⟨Z,?_⟩
      change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
      rw [eval_subBound,hs Z]
      exact hZ.2
    obtain ⟨W,hW⟩:=(rankOnly_iff_vectorOnly M HV n s).mpr hvec
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rankSpec) at hW
    rw [eval_subBound,hs W] at hW
    refine ⟨W,?_⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec)
    rw [eval_subBound,hs W]
    exact ⟨(sparseInput_independent M n (s 0) Z W).mp hZ.1,hW⟩
end ATG.PaperIVBalanced1079
