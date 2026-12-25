import PaperIIINativeSelectorDNF
import PaperIIIMCVPDNFIteration

namespace ATGPaperIIINativeSelectorEdge
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

/-- The selector's nine signed physical reads, as literal bounded syntax.
    Free 0=address, 1=polarity (0 positive,1 negative),
    2=q,3=n,4=T; 5..12=the eight descriptor components. -/
def cHead (q n : E) := add (add q (numeral 2)) (add n (numeral 2))
def hCol (q n T j x : E) := add (cHead q n) (add (mul j (succ T)) x)
def cCell (q n T : E) := add (cHead q n) (mul (numeral 2) (succ T))
def cCol (q n T j x : E) := add (cCell q n T) (mul (numeral 2) (add (mul j (succ T)) x))
def cOut (q n T : E) := add (cCell q n T) (mul (numeral 4) (succ T))
def reqTerm (u p q n T c h h0 h1 l d0 d1 : E) : P :=
  let pos := eq p zero
  or (and (eq u c) pos)
    (or (and (eq u (add (add q (numeral 2)) h)) pos)
      (or (and (eq u (hCol q n T zero h0)) pos)
        (or (and (eq u (hCol q n T one h1)) pos)
          (or (and (eq u (add (cOut q n T) l)) pos)
            (or (and (eq u (cCol q n T zero h0)) (iff pos (eq d0 (numeral 2))))
              (or (and (eq u (succ (cCol q n T zero h0))) (iff pos (eq d0 one)))
                (or (and (eq u (cCol q n T one h1)) (iff pos (eq d1 (numeral 2))))
                    (and (eq u (succ (cCol q n T one h1))) (iff pos (eq d1 one))))))))))

def reqFormula : Formula :=
  reqTerm (free 0) (free 1) (free 2) (free 3) (free 4)
    (free 5) (free 6) (free 7) (free 8) (free 9) (free 11) (free 12) 0

def reqEnv {M : Model} (u p q n T : M.Num) (S : Selector M) : NEnv M :=
  fun i=>if i=0 then u else if i=1 then p else if i=2 then q else if i=3 then n else if i=4 then T
    else if i=5 then S.c else if i=6 then S.h else if i=7 then S.h0 else if i=8 then S.h1
    else if i=9 then S.l else if i=10 then S.insym else if i=11 then S.d0 else S.d1

theorem req_eval (M : Model) (u p q n T : M.Num) (S : Selector M) (s : SEnv M) :
    Eval M (reqEnv u p q n T S) s reqFormula ↔ Req M q n T S u (p=M.zero) := by
  simp only [reqFormula,reqTerm,reqEnv,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    eq,iff,imp,free,zero,one,add,mul,succ,numeral,cHead,cCell,hCol,cCol,cOut,Eval,evalTerm,
    evalNatTerm_generic,if_true,if_false,Req,inCol,headCol,headBaseM,cellCol,cellBaseM,outLenCol,outBaseM,suc]
  simp [eq_iff_iff,iff_iff_implies_and_implies]
  exact ⟨id,id⟩

def selectorKey (c h h0 h1 l a d0 d1 : E) : E :=
  pairE c (pairE h (pairE h0 (pairE h1 (pairE l (pairE a (pairE d0 d1))))))
def selectorKeyM (M : Model) (S : Selector M) : M.Num :=
  ATG.GuardedResourcePrograms.pairM M S.c (ATG.GuardedResourcePrograms.pairM M S.h
    (ATG.GuardedResourcePrograms.pairM M S.h0 (ATG.GuardedResourcePrograms.pairM M S.h1
      (ATG.GuardedResourcePrograms.pairM M S.l (ATG.GuardedResourcePrograms.pairM M S.insym
        (ATG.GuardedResourcePrograms.pairM M S.d0 S.d1))))))

def clauseKey (M : Model) (S : Selector M) (extra : M.Num) : M.Num :=
  ATG.GuardedResourcePrograms.pairM M (selectorKeyM M S) extra

def literalKey (M : Model) (u p : M.Num) := ATG.GuardedResourcePrograms.pairM M u p

def extraKey (M : Model) (u p : M.Num) := suc M (literalKey M u p)

/-- Ambient n slots: g,r,q,n,T,B (B bounds each descriptor component).
    Edge's free 0=z (time), 1=old rail, 2=clause; its tail is these ambient slots.
    A clause carries (descriptor,optional extra literal). extra=0 selects
    no extra; extra=suc rail chooses one additional old-bit read. -/
def nativeSelectorAnd : Formula :=
  let u:=free 1
  let C:=free 2
  let q:=free 5
  let n:=free 6
  let T:=free 7
  let B:=free 8
  (existsN B fun c=>existsN B fun h=>existsN B fun h0=>existsN B fun h1=>
    existsN B fun l=>existsN B fun a=>existsN B fun d0=>existsN B fun d1=>
    existsN (free 3) fun extra=>and (eq C (pairE (selectorKey c h h0 h1 l a d0 d1) extra))
      (or (existsN (free 3) fun x=>existsN one fun p=>
        and (eq u (pairE x p)) (reqTerm x p q n T c h h0 h1 l d0 d1))
        (eq extra (succ u)))) 0

def SelectorBound (M : Model) (B : M.Num) (S : Selector M) : Prop :=
  M.le S.c B ∧ M.le S.h B ∧ M.le S.h0 B ∧ M.le S.h1 B ∧ M.le S.l B ∧
  M.le S.insym B ∧ M.le S.d0 B ∧ M.le S.d1 B

theorem selectorKey_injective (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (A B : Selector M) (h : selectorKeyM M A=selectorKeyM M B) : A=B := by
  let BF:=basic_facts M HV s
  unfold selectorKeyM at h
  obtain ⟨hC,h⟩ := pairM_injective BF HV s _ _ _ _ h
  obtain ⟨hH,h⟩ := pairM_injective BF HV s _ _ _ _ h
  obtain ⟨h0,h⟩ := pairM_injective BF HV s _ _ _ _ h
  obtain ⟨h1,h⟩ := pairM_injective BF HV s _ _ _ _ h
  obtain ⟨hl,h⟩ := pairM_injective BF HV s _ _ _ _ h
  obtain ⟨ha,h⟩ := pairM_injective BF HV s _ _ _ _ h
  obtain ⟨hd0,hd1⟩ := pairM_injective BF HV s _ _ _ _ h
  cases A
  cases B
  simp_all

-- Exact direct interpretation uses the identical finite disjunction as reqFormula.
theorem nativeSelectorAnd_sem (M : Model) (n : NEnv M) (s : SEnv M) (z u C : M.Num) :
    Edge M nativeSelectorAnd n s z u C ↔
    ∃ S : Selector M,SelectorBound M (n 5) S ∧ ∃ extra,M.le extra (n 0) ∧
      C=clauseKey M S extra ∧
      ((∃ x,M.le x (n 0) ∧ ∃ p,M.le p M.one ∧ u=literalKey M x p ∧ Req M (n 2) (n 3) (n 4) S x (p=M.zero)) ∨
      extra=suc M u) := by
  simp only [Edge,nativeSelectorAnd,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    eq,one,succ,free,selectorKey,pairE,Eval,evalTerm,push,pairT_model,evalNatTerm_generic]
  have hreq (c h h0 h1 l a d0 d1 extra x p : M.Num) :
      Eval M (push p (push x (push extra (push d1 (push d0 (push a (push l (push h1 (push h0 (push h (push c (push z (push u (push C n)))))))))))))) s
        (reqTerm (fun d=>.var (d-10)) (fun d=>.var (d-11))
          (free 5) (free 6) (free 7)
          (fun d=>.var (d-1)) (fun d=>.var (d-2)) (fun d=>.var (d-3)) (fun d=>.var (d-4))
          (fun d=>.var (d-5)) (fun d=>.var (d-7)) (fun d=>.var (d-8)) 11) ↔
      Req M (n 2) (n 3) (n 4) ⟨c,h,h0,h1,l,a,d0,d1⟩ x (p=M.zero) := by
    simp only [reqTerm,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      eq,iff,imp,free,zero,one,add,mul,succ,numeral,cHead,cCell,hCol,cCol,cOut,Eval,evalTerm,
      evalNatTerm_generic,push,Req,inCol,headCol,headBaseM,cellCol,cellBaseM,outLenCol,outBaseM,suc]
    simp [eq_iff_iff,iff_iff_implies_and_implies]
    exact ⟨id,id⟩
  constructor
  · rintro ⟨c,hc,h,hh,h0,hh0,h1,hh1,l,hl,a,ha,d0,hd0,d1,hd1,e,he,hC,H⟩
    refine ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,⟨hc,hh,hh0,hh1,hl,ha,hd0,hd1⟩,e,he,hC,?_⟩
    rcases H with ⟨x,hx,p,hp,hu,H⟩|H
    · exact Or.inl ⟨x,hx,p,hp,hu,(hreq c h h0 h1 l a d0 d1 e x p).mp H⟩
    · exact Or.inr H
  · rintro ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,⟨hc,hh,hh0,hh1,hl,ha,hd0,hd1⟩,e,he,hC,H⟩
    refine ⟨c,hc,h,hh,h0,hh0,h1,hh1,l,hl,a,ha,d0,hd0,d1,hd1,e,he,hC,?_⟩
    rcases H with ⟨x,hx,p,hp,hu,H⟩|H
    · exact Or.inl ⟨x,hx,p,hp,hu,(hreq c h h0 h1 l a d0 d1 e x p).mpr H⟩
    · exact Or.inr H

end ATGPaperIIINativeSelectorEdge
#print axioms ATGPaperIIINativeSelectorEdge.req_eval
#print axioms ATGPaperIIINativeSelectorEdge.selectorKey_injective
#print axioms ATGPaperIIINativeSelectorEdge.nativeSelectorAnd_sem
