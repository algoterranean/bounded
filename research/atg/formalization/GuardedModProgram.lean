import GuardedModProjection

/-! Actual pure guarded program for the fixed-modulus prefix array,
composed from bounded comprehension, the native guarded scanner, and
bounded comprehension of chronological state flags. Both source
preprocessing and target projection are literal old-language formulas. -/
namespace ATG.GuardedPureMod
open ATG.GuardedResourcePrograms ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted ATG.BoundedSelectorEval
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIITrace ATGPaperIIIModSyntax ATGPaperIIIModNative
open ATGPaperIIINativeScanFormula ATGPaperIIINativeOnly
noncomputable section

def hostFormula : Formula :=
  let u := free 0
  let x := free 1
  (or (eq u (mul (numeral 24) x))
    (existsN x fun j=>existsN (numeral 23) fun k=>
      and (lt j x) (and (eq u (add (mul (numeral 24) j) k))
        (or (and (bit j 0) (fixedOne (trueIndices clause1) k))
            (and (not (bit j 0)) (fixedOne (trueIndices clause0) k)))))) 0

theorem eval_nat_raw (k : Nat) (n : Nat→Nat) (s : Nat→Bits) :
    (show Nat from evalTerm ATG.BoundedSelectorEval.raw n s (natTerm k))=k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change (show Nat from evalTerm ATG.BoundedSelectorEval.raw n s (natTerm k))+1=k+1
    rw [ih]

theorem fixedOne_raw_eval (L : List Nat) (k : E) (d : Nat)
    (n : Nat→Nat) (s : Nat→List Bool) :
    Eval ATG.BoundedSelectorEval.raw n s (fixedOne L k d) ↔
      (show Nat from evalTerm ATG.BoundedSelectorEval.raw n s (k d))∈L := by
  induction L with
  | nil=>simp [fixedOne,Eval]
  | cons j js ih=>
    simp only [fixedOne,PaperI.NativeFormula.or,eq,numeral,Eval,eval_nat_raw,ih,List.mem_cons]

theorem trueIndices_iff (X : Bits) (i : Nat) :
    i∈trueIndices X ↔ X.getD i false=true := by
  unfold trueIndices
  simp only [List.mem_filter,List.mem_range]
  constructor
  · exact fun h=>h.2
  · intro h
    refine ⟨?_,h⟩
    by_contra! hh
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hh] at h
    contradiction

theorem hostFormula_eval (n : Nat→Nat) (s : Nat→Bits) (u : Nat) :
    Eval ATG.BoundedSelectorEval.raw (push u n) s hostFormula ↔
      u=24*n 0 ∨ (u<24*n 0 ∧ blockBit ((s 0).getD (u/24) false) (u%24)=true) := by
  unfold hostFormula
  simp only [PaperI.NativeFormula.or,eq,lt,PaperI.NativeFormula.and,bit,PaperI.NativeFormula.not,existsN,free,numeral,mul,add,Eval,evalTerm,eval_nat_raw,fixedOne_raw_eval]
  simp only [ATG.BoundedSelectorEval.raw,push,
    Nat.one_ne_zero,if_true,if_false,Nat.reduceAdd,Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD]
  change (u=24*n 0 ∨ ∃ j≤n 0,∃ k≤23,(j≤n 0 ∧ j≠n 0) ∧ u=24*j+k ∧
      ((((s 0)[j]?).getD false=true ∧ k∈trueIndices clause1) ∨
      (((s 0)[j]?).getD false≠true ∧ k∈trueIndices clause0))) ↔ _
  constructor
  · rintro (h|⟨j,hj,k,hk,⟨hj',hne⟩,hu,hbit⟩)
    · exact Or.inl h
    · have hjl : j<n 0 := by omega
      have huj : u/24=j := by omega
      have huk : u%24=k := by omega
      refine Or.inr ⟨by omega,?_⟩
      rw [huj,huk]
      rcases hbit with ⟨hX,hK⟩|⟨hX,hK⟩
      · have h := (trueIndices_iff clause1 k).mp hK
        simpa [blockBit,hX,List.getD_eq_getElem?_getD] using h
      · have hX' : ((s 0)[j]?).getD false=false := by cases he:((s 0)[j]?).getD false <;> simp_all
        have h := (trueIndices_iff clause0 k).mp hK
        simpa [blockBit,hX',List.getD_eq_getElem?_getD] using h
  · rintro (h|⟨hu,hb⟩)
    · exact Or.inl h
    · refine Or.inr ⟨u/24,by omega,u%24,by omega,⟨by omega,by omega⟩,by omega,?_⟩
      cases hX : ((s 0)[u/24]?).getD false
      · refine Or.inr ⟨by simp [hX],(trueIndices_iff clause0 _).mpr ?_⟩
        simpa [blockBit,hX,List.getD_eq_getElem?_getD] using hb
      · refine Or.inl ⟨rfl,(trueIndices_iff clause1 _).mpr ?_⟩
        simpa [blockBit,hX,List.getD_eq_getElem?_getD] using hb

def projectionFormula (m : Nat) : Formula :=
  let u := free 0
  let r := free 1
  (or (eq u (mul (succ r) (numeral m)))
    (existsN r fun j=>existsN (numeral m) fun a=>and (lt a (numeral m))
      (and (eq u (addr m j a)) (bit (checkpoint m j a r r) 0)))) 0

theorem projectionFormula_eval (m : Nat) (n : Nat→Nat) (s : Nat→Bits) (u : Nat) :
    Eval ATG.BoundedSelectorEval.raw (push u n) s (projectionFormula m) ↔
      u=(n 0+1)*m ∨ ∃ j≤n 0,∃ a<m, u=j*m+a ∧
        bitAt (s 0) (checkpointN m j a (n 0) (n 0)) := by
  simp [projectionFormula,checkpoint,checkpointN,addr,stride,strideN,base,fieldsBase,inputWidth,
    timeBound,T,N,existsN,free,numeral,eq,lt,PaperI.NativeFormula.and,bit,PaperI.NativeFormula.or,add,mul,succ,one,Eval,evalTerm,eval_nat_raw]
  simp [ATG.BoundedSelectorEval.raw,push,bitAt,List.getD_eq_getElem?_getD,
    Nat.lt_iff_le_and_ne,Nat.add_assoc]
  constructor
  · rintro (h|⟨j,hj,a,ha,hstrict,hu,hbit⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j,hj,a,hstrict,hu,hbit⟩
  · rintro (h|⟨j,hj,a,hstrict,hu,hbit⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j,hj,a,hstrict.1,hstrict,hu,hbit⟩

/-- Canonical output bit from a bounded comprehension; this avoids
    mistaking a marker for a data bit. -/
theorem comp_trim_bit (f : Formula) (n : Nat→Nat) (s : Nat→Bits) (u b : Nat) (hu : u<b) :
    ATG.NonstandardStrings.rawBit u (trim (comp f n s b)) ↔
      Eval ATG.BoundedSelectorEval.raw (push u n) s f := by
  rw [trim_bit]
  exact comp_bit f n s b u hu

theorem comp_host_exact (n : Nat→Nat) (s : Nat→Bits) :
    trim (comp hostFormula n s (24*n 0+1)) = mark (host (s 0) (n 0)) := by
  apply canon_ext (trim_canon _) (Or.inr (by simp [mark]))
  intro u
  by_cases hu : u<24*n 0+1
  · rw [comp_trim_bit _ _ _ _ _ hu,hostFormula_eval]
    by_cases hm : u=24*n 0
    · have hlen := host_length (s 0) (n 0)
      simp [hm,ATG.NonstandardStrings.rawBit,mark,←hlen,List.getElem?_append_right]
    · have hlt : u<24*n 0 := by omega
      have hlen := host_length (s 0) (n 0)
      have hbit := host_bit (s 0) (n 0) u hlt
      simp only [hm,false_or,hlt,true_and,ATG.NonstandardStrings.rawBit,mark,List.getElem?_append_left (by omega : u<(host (s 0) (n 0)).length)]
      simpa [List.getD_eq_getElem?_getD] using congrArg (fun b : Bool=>b=true) hbit.symm
  · have h1 := (trim_length (comp hostFormula n s (24*n 0+1))).trans_eq
          (comp_length hostFormula n s (24*n 0+1))
    have h2 : (mark (host (s 0) (n 0))).length=24*n 0+1 := by simp [mark,host_length]
    exact ⟨fun h=>(hu ((rawBit_lt h).trans_le h1)).elim,fun h=>(hu (h2 ▸ rawBit_lt h)).elim⟩

theorem comp_projection_exact (m r H : Nat) (X : Bits) (hm : 0<m) (hH : 1+24*r≤H)
    (n : Nat→Nat) (s : Nat→Bits) (hr : n 0=r)
    (hs : s 0=guardedWord (markedCode m) H (1+24*r) (mark (host X r))) :
    trim (comp (projectionFormula m) n s ((r+1)*m+1))=primeWord m r X := by
  apply canon_ext (trim_canon _) (primeWord_canon _ _ _)
  intro u
  by_cases hu : u<(r+1)*m+1
  · rw [comp_trim_bit _ _ _ _ _ hu,projectionFormula_eval,hr,hs]
    unfold primeWord
    rw [dif_pos hm]
    let P := concretePrefix m r X hm
    have hlen : (ATGPaperIIIModSyntax.rowWord P).length=(r+1)*m+1 := rowWord_shape P
    by_cases he : u=(r+1)*m
    · simp [he,ATG.NonstandardStrings.rawBit,ATGPaperIIIModSyntax.rowWord,ATGPaperIIIModSyntax.rowData,mark,List.getElem?_append_right]
    · have hu' : u<(r+1)*m := by omega
      have hj : u/m≤r := by
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hu')
      have ha : u%m<m := Nat.mod_lt _ hm
      have hrec : u=u/m*m+u%m := by simpa [Nat.mul_comm] using (Nat.div_add_mod u m).symm
      have hb : bitAt (ATGPaperIIIModSyntax.rowWord P) u ↔ ATG.NonstandardStrings.rawBit u (ATGPaperIIIModSyntax.rowWord P) := by
        simp [bitAt,ATG.NonstandardStrings.rawBit,List.getD_eq_getElem?_getD]
      rw [← hb]
      simp only [he,false_or]
      constructor
      · rintro ⟨j,hj',a,ha',he',hbit⟩
        rw [he']
        simpa [primeWord,hm,P] using (guarded_checkpoint hm le_rfl hH j a hj' ha').mp hbit
      · intro hb'
        refine ⟨u/m,hj,u%m,ha,hrec,?_⟩
        apply (guarded_checkpoint hm le_rfl hH (u/m) (u%m) hj ha).mpr
        rw [←hrec]
        simpa [primeWord,hm,P] using hb'
  · have h1 := (trim_length (comp (projectionFormula m) n s ((r+1)*m+1))).trans_eq
          (comp_length (projectionFormula m) n s ((r+1)*m+1))
    have h2 := primeWord_length_le m r X
    exact ⟨fun h=>(hu ((rawBit_lt h).trans_le h1)).elim, fun h=>(hu ((rawBit_lt h).trans_le h2)).elim⟩

#print axioms eval_nat_raw
#print axioms fixedOne_raw_eval
#print axioms trueIndices_iff
#print axioms hostFormula_eval
#print axioms projectionFormula_eval
#print axioms comp_trim_bit
#print axioms comp_host_exact
#print axioms comp_projection_exact
end
end ATG.GuardedPureMod
