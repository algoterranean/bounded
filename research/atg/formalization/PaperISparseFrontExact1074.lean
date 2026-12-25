import PaperISparseFront1073

namespace PaperI.SparseFrontExact1074
open PaperI.Native SparseEnumeration1072 SparseFront1073
open ATG.PaperII PCMKernelClosure PCMWordCompFull PCMRecordHeadStep PCMRecordFields
open ControllerWordOps PCMEnum
open CanonicalClockNative (U)
noncomputable section
set_option maxHeartbeats 800000

theorem positive_exact (w:Word):isPositive w=true↔w≠[] := by
  unfold isPositive eq
  have he:=eqW_exact id (fun _=>[]) w
  cases h: eqW id (fun _=>[]) w <;> simp_all

theorem zeros_code (k:Nat):wordCode (List.replicate k false)+1=2^k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [Nat.pow_succ,List.replicate_succ,wordCode]
    omega

theorem digits_zeros (w:Word)(hn:0<w.length):
    tailDigits w=List.replicate (tailDigits w).length false ↔ w.length=2^w.length.log2 := by
  have hd:=tailDigits_length w hn
  have hcode:wordCode (tailDigits w)=w.length-1:=by
    rw [tailDigits,predWord_tail,List.length_tail,wordAt_inverse]
  constructor
  · intro h
    have he:=zeros_code (tailDigits w).length
    rw [←h,hcode,hd] at he
    omega
  · intro h
    have hh:wordCode (List.replicate (tailDigits w).length false)=w.length-1:=by
      have he:=zeros_code (tailDigits w).length
      rw [hd] at he ⊢
      omega
    have henc:wordCode (tailDigits w)=wordCode (List.replicate (tailDigits w).length false):=hcode.trans hh.symm
    have hh:=congrArg wordAt henc
    simpa only [wordAt_complete] using hh

theorem sparseTest_iff (w:Word):sparseTest w=true↔distinguished w=true := by
  rw [distinguished_iff]
  unfold sparseTest
  simp only [Bool.and_eq_true,isZero_exact,positive_exact]
  constructor
  · rintro ⟨⟨hw,hj⟩,hd⟩
    have hn:0<w.length:=by
      by_contra hn
      have hz:w=[]:=List.length_eq_zero_iff.mp (by omega)
      subst w
      exact hj (by decide)
    have hs:sparseIndex w>0:=by rw [jWord_exact w hn,U] at hj;exact Nat.pos_of_ne_zero (by simpa [List.replicate_eq_nil_iff] using hj)
    have hp: w.length=2^w.length.log2:=(digits_zeros _ hn).mp hd
    refine ⟨sparseIndex w,hs,?_⟩
    have he:w.length=sparseLength (sparseIndex w):=by
      have hlog:w.length.log2=sparseIndex w+2:=by unfold sparseIndex at hs ⊢;omega
      rw [sparseLength,←hlog]
      exact hp
    calc
      w=List.replicate w.length false:=hw
      _=sparseWord (sparseIndex w):=by rw [he];rfl
  · rintro ⟨j,hj,rfl⟩
    have hn:0<(sparseWord j).length:=by rw [(sparse_index j).1];exact Nat.two_pow_pos _
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [sparseWord]
    · rw [jWord_exact _ hn,(sparse_index j).2,U]
      simp [List.replicate_eq_nil_iff,show j≠0 by omega]
    · apply (digits_zeros _ hn).mpr
      rw [(sparse_index j).1]
      simp [sparseLength,Nat.log2_two_pow]

theorem sparseTest_exact (w:Word):sparseTest w=distinguished w:=Bool.eq_iff_iff.mpr (sparseTest_iff w)
theorem distinguished_rep : BRep distinguished := by
  have he:sparseTest=distinguished:=funext sparseTest_exact
  rw [←he]
  exact sparseTest_rep

#print axioms zeros_code
#print axioms digits_zeros
#print axioms sparseTest_exact
#print axioms distinguished_rep
end
end PaperI.SparseFrontExact1074
