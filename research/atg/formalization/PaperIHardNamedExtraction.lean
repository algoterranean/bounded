import PaperIHardPathComprehension
import PaperIHardFailure
import PaperIHardJoinedGenerator
import GuardedAdviceAppointment

/-! Bounded actual path extraction as a single finite advice program.
Every metadata input is supplied by an ordinary named numerical term. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.BoundedSelectorEval
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

def extractProg (q b n T h N k base W : AProgram) : AProgram :=
  .comp pathExtractFormula
    (.consN q (.consN b (.consN n (.consN T (.consN h (.consN N
      (.consN k (.consN base .nilN))))))))
    (.consS W .nilS) (.add .one (.mul (.add .one k) N))

theorem extractProg_eval (m : Nat) (H : Nat→Nat) (u : Nat) (X : Bits) (a : Nat→Nat)
    (q b n T h N k base W : AProgram) (L : Layout) (F Z : Bits) (S : Nat)
    (hq : getN (runA m H u X a q)=L.q) (hb : getN (runA m H u X a b)=width L.q)
    (hn : getN (runA m H u X a n)=F.length) (hT : getN (runA m H u X a T)=S)
    (hh : getN (runA m H u X a h)=L.h) (hN : getN (runA m H u X a N)=L.N)
    (hk : getN (runA m H u X a k)=L.k) (hbase : getN (runA m H u X a base)=pathBase L)
    (hW : getS (runA m H u X a W)=Z) (HF : Fits L)
    (hcheck : checkPackedTrace .search (marked L) (mark F) S Z=true)
    (hlong : L.h<F.length) (hS : L.h+2+L.k≤S) :
    getS (runA m H u X a (extractProg q b n T h N k base W))=mark (pathAssignment L) := by
  let w := pathWidth L
  have hl : (pathAssignment L).length=w := by simp [pathAssignment,w]
  have hraw : Canon (mark (pathAssignment L)) := Or.inr (by simp [mark])
  unfold extractProg
  change trim (comp pathExtractFormula
    (numEnv (Value.nums [getN (runA m H u X a q),getN (runA m H u X a b),getN (runA m H u X a n),getN (runA m H u X a T),
      getN (runA m H u X a h),getN (runA m H u X a N),getN (runA m H u X a k),getN (runA m H u X a base)]))
    (strEnv (Value.strs [getS (runA m H u X a W)])) (1+(1+getN (runA m H u X a k))*getN (runA m H u X a N)))=_
  rw [hq,hb,hn,hT,hh,hN,hk,hbase,hW,show 1+(1+L.k)*L.N=w+1 by simp [w,pathWidth,Nat.add_comm]]
  apply canon_ext (trim_canon _) hraw
  intro i
  rw [trim_bit]
  by_cases hi:i<w+1
  · have he := comp_bit pathExtractFormula
        (numEnv (Value.nums [L.q,width L.q,F.length,S,L.h,L.N,L.k,pathBase L]))
        (strEnv (Value.strs [Z])) (w+1) i hi
    change raw.bit i (comp pathExtractFormula _ _ (w+1)) ↔ _
    rw [he]
    have hn' : numEnv (Value.nums [L.q,width L.q,F.length,S,L.h,L.N,L.k,pathBase L])=pathExtractEnv L F S := rfl
    have hs : strEnv (Value.strs [Z])=(fun j=>if j=0 then Z else []) := by
      funext j;cases j <;> rfl
    rw [hn',hs]
    have heval : Eval listModel (push i (pathExtractEnv L F S)) (fun j=>if j=0 then Z else []) pathExtractFormula ↔
      Eval listModel (push i (pathExtractEnv L F S)) (fun _=>Z) pathExtractFormula := by
      simp [pathExtractFormula,pathMarker,PaperI.NativeFormula.or,PaperI.NativeFormula.and,
        existsN,eq,lt,add,mul,succ,PaperI.NativeFormula.one,free,numeral,bit,Eval,evalTerm,push,listModel,eval_natTerm_expanded]
    change Eval listModel (push i (pathExtractEnv L F S)) (fun j=>if j=0 then Z else []) pathExtractFormula↔_
    rw [heval,pathExtract_standard L F Z S i]
    by_cases hm:i=w
    · subst i
      simp only [w,rawBit,mark,hl]
      have hlast : (pathAssignment L ++ [true])[pathWidth L]?=some true := by
        simp [List.getElem?_append,hl,w]
      rw [hlast]
      simp
    · have hii:i<w := by omega
      have hd:i/L.N≤L.k := by
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul HF.npos).mpr hii)
      have hv:i%L.N<L.N := Nat.mod_lt _ HF.npos
      have hindex : i=pathIndex L (i/L.N) (i%L.N) := by
        unfold pathIndex;rw [Nat.mul_comm];exact (Nat.mod_add_div i L.N).symm.trans (Nat.add_comm _ _)
      have huniq : ∀ j≤L.k,∀ v<L.N,i=pathIndex L j v→j=i/L.N∧v=i%L.N := by
        intro j hj v hv he
        rw [he]
        unfold pathIndex
        rw [Nat.mul_comm j L.N,Nat.mul_add_div HF.npos,Nat.div_eq_of_lt hv,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
        exact ⟨rfl,rfl⟩
      rw [show i=pathWidth L ↔ False from iff_false_intro hm]
      simp only [false_or]
      have hbit : rawBit i (mark (pathAssignment L)) ↔ i%L.N=pathVertex L (i/L.N) := by
        unfold rawBit mark
        rw [List.getElem?_append_left (hl.symm ▸ hii)]
        have h := pathAssignment_bit L HF (i/L.N) (i%L.N) hd hv
        rw [←hindex] at h
        exact h
      rw [hbit]
      constructor
      · rintro ⟨j,hj,v,hv',he,hb'⟩
        obtain ⟨rfl,rfl⟩:=huniq j hj v hv' he
        exact (supplied_path_coordinate L HF F Z S _ _ hcheck hlong hS hj hv').mp hb'
      · intro hp
        exact ⟨i/L.N,hd,i%L.N,hv,hindex,(supplied_path_coordinate L HF F Z S _ _ hcheck hlong hS hd hv).mpr hp⟩
  · have hc : (comp pathExtractFormula
        (numEnv (Value.nums [L.q,width L.q,F.length,S,L.h,L.N,L.k,pathBase L]))
        (strEnv (Value.strs [Z])) (w+1)).length=w+1 := comp_length _ _ _ _
    constructor
    · intro hh;exact (hi (hc ▸ rawBit_lt hh)).elim
    · intro hh;have hlt:=rawBit_lt hh;rw [mark,List.length_append,hl] at hlt;exact (hi hlt).elim

#print axioms extractProg_eval
end
end PaperI.HardNative
