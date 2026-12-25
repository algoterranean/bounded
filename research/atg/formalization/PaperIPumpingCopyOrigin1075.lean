import PaperIPumpingCopyDense1075
import PaperIPumpingModelParse1073

/-! Literal old-language origin table for the dense copied rows.
The table maps a new row to its source row, block tag, and copy number,
using the actual count arrays. The local changes to parse fields are
separate. -/
namespace ATG.PaperIPumpingCopyOrigin1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open PaperI.RelDFA
set_option maxHeartbeats 1800000
noncomputable section

def originIdx (M:Model)(t tag copy r:M.Num):M.Num :=
  pairM M (pairM M (pairM M t tag) copy) r

def originE (t tag copy r:E):E := pair (pair (pair t tag) copy) r

/-- Free nums 0:index 1:h 2:outside count 3:context count 4:inner
count 5:k 6:new total. Strings [outsideMask,outsideCount,
contextMask,contextCount,innerMask,innerCount]. -/
def selector : Formula :=
  let b:=free 0
  let h:=free 1
  let o:=free 2
  let c:=free 3
  let k:=free 5
  let n:=free 6
  let rowAt:=fun r rank (s:Nat)=>bit (add (mul r (add h (lit 1))) rank) s
  (ex n fun t=>ex (lit 2) fun tag=>ex k fun j=>ex h fun r=>ex h fun u=>
    conj [lt t n,lt r h,eq b (originE t tag j r),
      or (conj [eq tag (lit 0),eq j (lit 0),bit r 0,rowAt r u 1,eq t u])
        (or (conj [eq tag (lit 1),lt j k,bit r 2,rowAt r u 3,
            eq t (add (add o (mul j c)) u)])
          (conj [eq tag (lit 2),eq j (lit 0),bit r 4,rowAt r u 5,
            eq t (add (add o (mul k c)) u)]))]) 0

def nenv (M:Model)(h o c i k:M.Num):NEnv M :=
  fun n=>if n=0 then h else if n=1 then o else if n=2 then c else if n=3 then i else if n=4 then k else copySize M o c i k

def senv (M:Model){h:M.Num}(D:Masks M h):SEnv M :=
  fun n=>if n=0 then D.out.X else if n=1 then D.out.C else if n=2 then D.ctx.X else if n=3 then D.ctx.C else if n=4 then D.inn.X else D.inn.C

def Origin (M:Model){h:M.Num}(D:Masks M h)(k t tag j r:M.Num):Prop :=
  (tag=M.zero ∧ j=M.zero ∧ nodeLegal D k (.outside r) ∧ target D k (.outside r) t) ∨
  (tag=M.one ∧ nodeLegal D k (.context j r) ∧ target D k (.context j r) t) ∨
  (tag=nv M 2 ∧ j=M.zero ∧ nodeLegal D k (.inside r) ∧ target D k (.inside r) t)

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem selector_exact {h:M.Num}(D:Masks M h)(k b:M.Num):
    Eval M (push b (nenv M h D.out.total D.ctx.total D.inn.total k)) (senv M D) selector ↔
    ∃ t,strict M t (copySize M D.out.total D.ctx.total D.inn.total k)∧
    ∃ tag,M.le tag (nv M 2)∧∃ j,M.le j k∧∃ r,strict M r h∧
      b=originIdx M t tag j r ∧ Origin M D k t tag j r := by
  let h0 : nv M 0=M.zero:=rfl
  have h1:=nv_one A HV ss
  simp only [selector,ex,conj,eq,lt,add,mul,lit,free,bit,GrammarParseFormula.or,GrammarParseFormula.and,
    originE,pair,pairT_model,numVal_eq,Eval,evalTerm,push,nenv,senv,
    if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide,
    h0,h1,originIdx,strict,and_true,Nat.zero_add]
  -- Each supplied count bit is an actual unique rank. Convert the
  -- three cases directly using the legal target definition.
  constructor
  · rintro ⟨t,_,tag,htag,j,hj,r,_,u,hu,ht,hr,he,hcase⟩
    refine ⟨t,ht,tag,htag,j,hj,r,hr,he,?_⟩
    rcases hcase with ⟨hTag,hj0,hbit,hrow,htgt⟩|⟨hTag,hjlt,hbit,hrow,htgt⟩|⟨hTag,hj0,hbit,hrow,htgt⟩
    · have hc:CountAt M h r u D.out.C:=⟨(A.B11 _ _).mp hu,hrow⟩
      have hl:=PaperI.DenseRank1075.active_rank_lt A HV ss D.out.count (le_refl A _) hr hbit hc D.out.last
      exact Or.inl ⟨hTag,hj0,⟨hr,hbit⟩,⟨.outside u,hl,hc,htgt.symm⟩⟩
    · have hc:CountAt M h r u D.ctx.C:=⟨(A.B11 _ _).mp hu,hrow⟩
      have hl:=PaperI.DenseRank1075.active_rank_lt A HV ss D.ctx.count (le_refl A _) hr hbit hc D.ctx.last
      exact Or.inr (Or.inl ⟨hTag,⟨hjlt,hr,hbit⟩,⟨.context j u,⟨hjlt,hl⟩,⟨rfl,hc⟩,htgt.symm⟩⟩)
    · have hc:CountAt M h r u D.inn.C:=⟨(A.B11 _ _).mp hu,hrow⟩
      have hl:=PaperI.DenseRank1075.active_rank_lt A HV ss D.inn.count (le_refl A _) hr hbit hc D.inn.last
      exact Or.inr (Or.inr ⟨hTag,hj0,⟨hr,hbit⟩,⟨.inside u,hl,hc,htgt.symm⟩⟩)
  · rintro ⟨t,ht,tag,htag,j,hj,r,hr,he,hcase⟩
    rcases hcase with ⟨hTag,hj0,ha,rank,hlegal,hrank,htgt⟩|
      ⟨hTag,ha,rank,hlegal,hrank,htgt⟩|⟨hTag,hj0,ha,rank,hlegal,hrank,htgt⟩
    · cases rank with
      | outside u=>exact ⟨t,ht.1,tag,htag,j,hj,r,hr.1,u,(A.B11 _ _).mpr hrank.1,ht,hr,he,
          Or.inl ⟨hTag,hj0,ha.2,hrank.2,htgt.symm⟩⟩
      | context j u=>contradiction
      | inside u=>contradiction
    · cases rank with
      | outside u=>contradiction
      | context j' u=>
        obtain ⟨heq,hrank⟩:=hrank
        subst j'
        exact ⟨t,ht.1,tag,htag,j,hj,r,hr.1,u,(A.B11 _ _).mpr hrank.1,ht,hr,he,
          Or.inr (Or.inl ⟨hTag,ha.1,ha.2.2,hrank.2,htgt.symm⟩)⟩
      | inside u=>contradiction
    · cases rank with
      | outside u=>contradiction
      | context j u=>contradiction
      | inside u=>exact ⟨t,ht.1,tag,htag,j,hj,r,hr.1,u,(A.B11 _ _).mpr hrank.1,ht,hr,he,
          Or.inr (Or.inr ⟨hTag,hj0,ha.2,hrank.2,htgt.symm⟩)⟩

#print axioms selector_exact
end
end ATG.PaperIPumpingCopyOrigin1075
