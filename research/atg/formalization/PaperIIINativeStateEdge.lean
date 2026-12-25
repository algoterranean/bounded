import PaperIIINativeStateOr

namespace ATGPaperIIINativeStateEdge
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorEdgeSound ATGPaperIIINativeStateOr
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

/-- True control-state OR edges: a selected descriptor determines the
    unique actual source-table destination, or the frozen control state.
    Both rails of every next control coordinate are provided. No optional
    extra previous-cell read is needed (the clause's extra component is 0). -/
def nativeStateOr (code : Code) : Formula :=
  let z:=free 0
  let u:=free 1
  let x:=free 2
  let q:=free 5
  let n:=free 6
  let T:=free 7
  let B:=free 8
  (existsN B fun c=>existsN B fun h=>existsN B fun h0=>existsN B fun h1=>
    existsN B fun l=>existsN B fun a=>existsN B fun d0=>existsN B fun d1=>
    existsN (succ q) fun d=>existsN (succ q) fun y=>existsN one fun p=>
      and (eq u (pairE (selectorKey c h h0 h1 l a d0 d1) zero))
        (and (eq x (pairE y p)) (and (staticTerm q n T z c h h0 h1 l a d0 d1)
          (and (destTerm code c a d0 d1 d) (iff (eq p zero) (eq d y)))))) 0

theorem nativeStateOr_sem (M : Model) (C : Code) (n : NEnv M) (s : SEnv M) (z u x : M.Num) :
    Edge M (nativeStateOr C) n s z u x ↔
    ∃ S : Selector M,SelectorBound M (n 5) S ∧ u=clauseKey M S M.zero ∧
      StaticSelected M (n 2) (n 3) (n 4) z (s 0) S ∧
      ∃ d,M.le d (suc M (n 2)) ∧ Dest M C S d ∧
      ∃ y,M.le y (suc M (n 2)) ∧ ∃ p,M.le p M.one ∧ x=literalKey M y p ∧
        (p=M.zero ↔ d=y) := by
  simp only [Edge,nativeStateOr,existsN,PaperI.NativeFormula.and,eq,zero,one,succ,free,Eval,evalTerm,
    selectorKey,pairE,pairT_model,push,evalNatTerm_generic]
  have staticSem (c h h0 h1 l a d0 d1 d y p : M.Num) :
      Eval M (push p (push y (push d (push d1 (push d0 (push a (push l (push h1 (push h0 (push h (push c (push z (push u (push x n)))))))))))))) s
        (staticTerm (free 5) (free 6) (free 7) (free 0)
          (fun e=>.var (e-1)) (fun e=>.var (e-2)) (fun e=>.var (e-3)) (fun e=>.var (e-4))
          (fun e=>.var (e-5)) (fun e=>.var (e-6)) (fun e=>.var (e-7)) (fun e=>.var (e-8)) 11) ↔
      StaticSelected M (n 2) (n 3) (n 4) z (s 0) ⟨c,h,h0,h1,l,a,d0,d1⟩ := by
    simp only [staticTerm,staticSymbol,StaticSelected,symbolM,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      PaperI.NativeFormula.not,existsN,lt,le,eq,zero,one,succ,numeral,free,bit,add,Eval,evalTerm,push,
      evalNatTerm_generic]
    rfl
  have destSem (c h h0 h1 l a d0 d1 d y p : M.Num) :
      Eval M (push p (push y (push d (push d1 (push d0 (push a (push l (push h1 (push h0 (push h (push c (push z (push u (push x n)))))))))))))) s
        (destTerm C (fun e=>.var (e-1)) (fun e=>.var (e-6)) (fun e=>.var (e-7))
          (fun e=>.var (e-8)) (fun e=>.var (e-9)) 11) ↔ Dest M C ⟨c,h,h0,h1,l,a,d0,d1⟩ d := by
    simp only [destTerm,PaperI.NativeFormula.or,PaperI.NativeFormula.and,lt,le,eq,free,Eval,evalTerm,
      numeral,evalNatTerm_generic,push,Dest]
    rw [fixedDestTable_sem]
    rfl
  constructor
  · rintro ⟨c,hc,h,hh,h0,hh0,h1,hh1,l,hl,a,ha,d0,hd0,d1,hd1,d,hd,y,hy,p,hp,hu,hx,hs,hD,hPol⟩
    refine ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,⟨hc,hh,hh0,hh1,hl,ha,hd0,hd1⟩,hu,?_,d,hd,?_,y,hy,p,hp,hx,?_⟩
    · exact (staticSem c h h0 h1 l a d0 d1 d y p).mp hs
    · exact (destSem c h h0 h1 l a d0 d1 d y p).mp hD
    · exact ⟨hPol.1,hPol.2⟩
  · rintro ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,⟨hc,hh,hh0,hh1,hl,ha,hd0,hd1⟩,hu,hs,d,hd,hD,y,hy,p,hp,hx,hPol⟩
    refine ⟨c,hc,h,hh,h0,hh0,h1,hh1,l,hl,a,ha,d0,hd0,d1,hd1,d,hd,y,hy,p,hp,hu,hx,?_,?_,?_⟩
    · exact (staticSem c h h0 h1 l a d0 d1 d y p).mpr hs
    · exact (destSem c h h0 h1 l a d0 d1 d y p).mpr hD
    · exact ⟨hPol.mp,hPol.mpr⟩

end ATGPaperIIINativeStateEdge
#print axioms ATGPaperIIINativeStateEdge.nativeStateOr_sem
