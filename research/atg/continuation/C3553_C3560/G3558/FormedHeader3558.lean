import ReducedModel3550
import ClockOutput3518
import PaperIIBinarySourceSharpSlim2418

namespace G3510
open G3446 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVCompare ATG.BinaryPVGrammarBits
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVBoundedInduction ATG.BinaryPVIteration ATG.BinaryPVSelect
open ATG.PaperII.BinarySourceSharpSlim2418 ATG.BinaryPVCNCompiler
open ATG.NonstandardStrings ATG.CanonicalStrings PaperI.Native
noncomputable section
set_option maxHeartbeats 4000000

-- Strengthened actual search specification: least successful index.
theorem selectStage_first {n:Nat}(p:Code (n+1))(x:Args n)(k i:Nat)(hi:i<k)
    (hpos:evalCode p (push i x)≠0)(hneg:∀ j < i, evalCode p (push j x)=0):
    selectStage p x k=i+1:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    have he:selectStage p x (k+1)=if selectStage p x k=0 then
      if evalCode p (push k x)=0 then 0 else k+1 else selectStage p x k:=selectStep_exact p _ _ _
    rw [he]
    by_cases hk:i=k
    · subst i
      have hz:selectStage p x k=0:=(selectStage_spec p x k).2.1.mpr (fun ⟨j,hj,hj'⟩=>hj' (hneg j hj))
      rw [hz,if_pos rfl,if_neg hpos]
    · have hlt:i<k:=by omega
      rw [ih hlt,if_neg (by omega)]

theorem selTerm_first {n:Nat}(p:Sharp (n+1))(t:Term n)(x:Args n)(i:Nat)
    (hi:i≤(evalTerm t x).size)
    (hp:Holds standardStructure (extend i x) (bEmbed (sharpB p)))
    (hn:∀ j < i, ¬Holds standardStructure (extend j x) (bEmbed (sharpB p))):
    evalTerm (selTerm p t) x=i:=by
  unfold selTerm predT
  rw [show evalTerm (.app predCode (fun _=>searchTerm (.compose (sharpTest p)) (inclusiveClock t))) x=
    evalCode predCode (fun _=>evalTerm (searchTerm (.compose (sharpTest p)) (inclusiveClock t)) x) by rfl,
    pred_exact,searchTerm_exact,inclusiveClock_exact]
  rw [selectStage_first (.compose (sharpTest p)) x _ i (by omega)]
  · omega
  · change evalTerm (sharpTest p) (push i x)≠0
    rw [sharpTest_exact]
    exact fun h=>(boolNum_false _).mp h hp
  · intro j hj
    change evalTerm (sharpTest p) (push j x)=0
    rw [sharpTest_exact]
    exact (boolNum_false _).mpr (hn _ hj)

def qPred:Sharp 2:=.openF (.not (.eq (.app bitCode ![.var 1,.var 0]) one))
def qMag:Term 1:=selTerm qPred (.var 0)
def bMag:Term 1:=len (succ qMag)
def nMag:Term 1:=subTerm (len (.var 0)) one

theorem qPred_exact (E i:Nat):
    Holds standardStructure (extend i (fun _:Fin 1=>E)) (bEmbed (sharpB qPred))↔¬rawBit i E.bits:=by
  change ¬(value standardStructure (.app bitCode ![.var 1,.var 0])
    (extend i (fun _:Fin 1=>E))=value standardStructure one (extend i (fun _:Fin 1=>E)))↔_
  rw [standard_value,standard_value]
  change ¬(evalCode bitCode (fun j=>evalTerm (![.var 1,.var 0] j) (extend i (fun _:Fin 1=>E)))=1)↔_
  rw [eval_vec2,bitCode_exact,rawBit_numeric]
  rfl

theorem qMag_exact {E:Nat}{C:PaperI.Native.Code}(hp:parseMarked .decision E.bits=some C):
    evalTerm qMag (fun _:Fin 1=>E)=C.q:=by
  obtain ⟨body,hE,_,_,_,_⟩:=parseMarked_exact hp
  have hi:C.q≤E.size:=by rw [←Nat.size_eq_bits_len,hE];simp [mark]
  apply selTerm_first qPred (.var 0) _ _ hi
  · rw [qPred_exact,hE]
    unfold mark rawBit
    rw [List.append_assoc,List.getElem?_append_right (by simp)]
    simp
  · intro j hj
    rw [qPred_exact,hE]
    apply not_not_intro
    unfold mark rawBit
    rw [List.append_assoc,List.getElem?_append_left (by simpa using hj)]
    simp [hj]

theorem width_size (q:Nat):(q+1).size=width q:=by
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr (width_bound q)
  · have h: (q+1).log2 < (q+1).size:=Nat.lt_size.mpr (width_lower q)
    unfold width;omega

theorem bMag_exact {E:Nat}{C:PaperI.Native.Code}(hp:parseMarked .decision E.bits=some C):
    evalTerm bMag (fun _:Fin 1=>E)=width C.q:=by
  change (evalTerm qMag (fun _:Fin 1=>E)+1).size=_
  rw [qMag_exact hp,width_size]

theorem nMag_exact {F:Nat}{raw:PaperI.Native.Bits}(h:F.bits=mark raw):
    evalTerm nMag (fun _:Fin 1=>F)=raw.length:=by
  rw [nMag,subTerm_exact]
  change F.size-1=_
  rw [←Nat.size_eq_bits_len,h]
  simp [mark]

-- Trace length predicate on five supplied magnitudes q,b,n,t,L.
-- Only the index t is searched over the already physically paid Z length.
def traceLenTerm:Term 5:=
  add (add (mul (add (.var 1) two) (.var 2))
    (mul (succ (.var 0)) (add (add (add (.var 1) two) (add (.var 3) two))
      (mul (add (add (add (add (add (add (add two two) two) two) two) two) two) one) (succ (.var 0)))))) one

def timePred:Sharp 5:=.openF (.eq traceLenTerm (len (.var 4)))
def timeMag:Term 4:=selTerm timePred (.var 3)

theorem traceLenTerm_exact (t q b n Z:Nat):
    evalTerm traceLenTerm (![t,q,b,n,Z])=(q+2)*b+(t+1)*(q+2+(n+2)+15*(t+1))+1:=by rfl

theorem timePred_exact (q b n Z t:Nat):
    Holds standardStructure (extend t (![q,b,n,Z])) (bEmbed (sharpB timePred))↔
      (q+2)*b+(t+1)*(q+2+(n+2)+15*(t+1))+1=Z.size:=by
  change value standardStructure traceLenTerm (extend t ![q,b,n,Z])=
    value standardStructure (len (.var 4)) (extend t ![q,b,n,Z])↔_
  rw [standard_value,standard_value]
  change evalTerm traceLenTerm (![t,q,b,n,Z])=Z.size↔_
  rw [traceLenTerm_exact]

theorem timeMag_exact (q n Z t:Nat)(h:Z.size=nativeTraceLen q n t):
    evalTerm timeMag ![q,width q,n,Z]=t:=by
  have hpay:t≤Z.size:=h.symm ▸ traceLen_pays q n t
  have hpred: Holds standardStructure (extend t (![q,width q,n,Z])) (bEmbed (sharpB timePred)):=
    (timePred_exact q (width q) n Z t).mpr h.symm
  have hs:=selTerm_spec timePred (.var 3) (![q,width q,n,Z]) ⟨t,hpay,hpred⟩
  have he: nativeTraceLen q n (evalTerm timeMag ![q,width q,n,Z])=Z.size:=
    (timePred_exact q (width q) n Z _).mp hs.2
  exact traceLen_inj q n (he.trans h)

#print axioms selectStage_first
#print axioms selTerm_first
#print axioms qMag_exact
#print axioms bMag_exact
#print axioms nMag_exact
#print axioms timePred_exact
#print axioms timeMag_exact
end
end G3510
