import PaperIHardExtendFormula

namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalAmbient
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms (getS getN getNS getSS numEnv strEnv Value)
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.NonstandardArithmetic Filter
open ATG.BoundedSelectorEval
noncomputable section
set_option maxHeartbeats 2000000

def extendBound (q b n t : AProgram) : AProgram :=
  .add (.add (.mul (.add q (numeralProg 2)) b)
      (.mul (.add t (numeralProg 2)) (.add (.add (.add q (numeralProg 2)) (.add n (numeralProg 2)))
        (.mul (numeralProg 8) (.add t (numeralProg 2)))))) .one

def extendProg (q b n t E W : AProgram) : AProgram :=
  .comp hardExtendBody (.consN q (.consN b (.consN n (.consN t .nilN)))) (.consS E (.consS W .nilS)) (extendBound q b n t)

theorem extendBound_run (G : AdviceSeed) (q b n t : AProgram) (i : Nat) :
    nr G (extendBound q b n t) i=hardBase (nr G q i) (nr G b i) (nr G n i) (nr G t i+1) (nr G t i+2)+1 := by
  change (nr G q i+nr G (numeralProg 2) i)*nr G b i+
    (nr G t i+nr G (numeralProg 2) i)*((nr G q i+nr G (numeralProg 2) i)+(nr G n i+nr G (numeralProg 2) i)+
       nr G (numeralProg 8) i*(nr G t i+nr G (numeralProg 2) i))+1=_
  simp only [numeralProg_run,hardBase,hardStride]

theorem extendProg_run (G : AdviceSeed) (q b n t E W : AProgram) (i : Nat) (L : Layout)
    (H : Fits L) (hq:nr G q i=L.q) (hb:nr G b i=width L.q) (hn:nr G n i=L.h+1)
    (he:sr G E i=marked L)
    (hc:checkPackedTrace .search (marked L) (mark (hardLongInput L.h)) (nr G t i) (sr G W i)=true) :
    checkPackedTrace .search (marked L) (mark (hardLongInput L.h)) (nr G t i+1) (sr G (extendProg q b n t E W) i)=true := by
  let T:=nr G t i
  let F:=hardLongInput L.h
  let Z:=sr G W i
  let B:=hardBase L.q (width L.q) (L.h+1) (T+1) (T+2)+1
  obtain ⟨V,hv⟩:=actual_packed_trace_exists (F:=F) (T:=T+1) (marked_valid L H)
  have hs:=supplied_long_size L H F V (T+1) hv
  have hlen:F.length=L.h+1 := by simp [F,hardLongInput]
  have hB:B=V.length := by rw [hlen,←hardStride_exact] at hs; exact hs.1.symm
  have hcanon : Canon V := by
    obtain ⟨R,W,hg,he,_⟩:=(checkPacked_exact (unmark_mark F)).mp hv
    rw [he]
    exact Or.inr (by simp [packTrace,mark])
  have hnv:numEnv (Value.nums [L.q,width L.q,L.h+1,T])=exNums L.q (width L.q) (L.h+1) T := by
    funext j
    by_cases hj:j<4
    · interval_cases j <;> rfl
    · have hj':([L.q,width L.q,L.h+1,T]:List Nat).length≤j := by simp;omega
      simp [numEnv,getNS,exNums,List.getD_eq_getElem?_getD,List.getElem?_eq_none hj',
        show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]
  have hsv:strEnv (Value.strs [marked L,Z])=exStrs (marked L) Z := by
    funext j
    by_cases hj:j<2
    · interval_cases j <;> rfl
    · have hj':([marked L,Z]:List Bits).length≤j := by simp;omega
      simp [strEnv,getSS,exStrs,List.getD_eq_getElem?_getD,List.getElem?_eq_none hj',show j≠0 by omega,show j≠1 by omega]
  have hprog : sr G (extendProg q b n t E W) i=V := by
    change trim (comp hardExtendBody
      (numEnv (Value.nums [nr G q i,nr G b i,nr G n i,T]))
      (strEnv (Value.strs [sr G E i,Z])) (nr G (extendBound q b n t) i))=V
    rw [extendBound_run,hq,hb,hn,he]
    change trim (comp hardExtendBody (numEnv (Value.nums [L.q,width L.q,L.h+1,T])) (strEnv (Value.strs [marked L,Z])) B)=V
    apply canon_ext (trim_canon _) hcanon
    intro j
    rw [trim_bit]
    by_cases hj:j<B
    · change raw.bit j _ ↔ _
      rw [comp_bit _ _ _ _ _ hj,hnv,hsv]
      change Eval listModel (push j (exNums L.q (width L.q) (L.h+1) T)) (exStrs (marked L) Z) hardExtendBody↔bitAt V j
      rw [hardExtendBody_standard]
      exact hardExtendBit_exact L H Z V T j hc hv
    · have hC:=comp_length hardExtendBody (numEnv (Value.nums [L.q,width L.q,L.h+1,T])) (strEnv (Value.strs [marked L,Z])) B
      exact ⟨fun h=>(hj (hC ▸ rawBit_lt h)).elim,fun h=>(hj (hB.symm ▸ rawBit_lt h)).elim⟩
  rw [hprog]
  exact hv

#print axioms extendBound_run
#print axioms extendProg_run
end
end PaperI.HardNative
