import Tail
namespace Z2163
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154
noncomputable section
set_option maxHeartbeats 6000000

def doubleAddF {n:Nat} (a b:Term n):Form n :=
 .eq (addT (mulT C2 a) (mulT C2 b)) (mulT C2 (addT a b))
def doubleAddO : OpenFormula 2 :=
 .eq (addT (mulT C2 (.var 1)) (mulT C2 (.var 0))) (mulT C2 (addT (.var 1) (.var 0)))

theorem doubleAdd_base {n:Nat} (a:Term n):Derives [] (doubleAddF a C0) := by
 have h0:=binary_congr_right .add (mulT C2 a) _ _ (mul_zero_obj (C2:Term n))
 have h1:=binary_congr_right .mul C2 _ _ (add_zero_obj a)
 exact eq_trans_obj h0 (eq_trans_obj (add_zero_obj _) (eq_symm_object h1))

theorem doubleAdd_step {n:Nat} (a b:Term n):
 Derives [] (.imp (doubleAddF a b) (doubleAddF a (succT b))) := by
 apply Derives.impI
 let H:=doubleAddF a b
 have h:Derives [H] H:=Derives.hyp (by simp)
 have h0:=binary_congr_right .add (mulT C2 a) _ _ (weak0 (double_succ_obj b) (Γ:=[H]))
 have h1:=eq_trans_obj (weak0 (add_succ_obj (mulT C2 a) (succT (mulT C2 b))) (Γ:=[H]))
    (unary_congr_obj .succ _ _ (weak0 (add_succ_obj (mulT C2 a) (mulT C2 b))))
 have h2:=unary_congr_obj .succ _ _ (unary_congr_obj .succ _ _ h)
 have h3:=binary_congr_right .mul C2 _ _ (weak0 (add_succ_obj a b) (Γ:=[H]))
 have h4:=eq_trans_obj h3 (weak0 (double_succ_obj (addT a b)))
 exact eq_trans_obj h0 (eq_trans_obj h1 (eq_trans_obj h2 (eq_symm_object h4)))

theorem doubleAdd_closed : Derives [] (.all (embedOpen doubleAddO)) := by
 have h2:BaseTerm (C2:Term 2):=baseSucc (baseSucc (BaseTerm.zero _))
 have hb:BaseOpen doubleAddO:=BaseOpen.eq
   (baseAdd (baseMul h2 (BaseTerm.var _)) (baseMul h2 (BaseTerm.var _)))
   (baseMul h2 (baseAdd (BaseTerm.var _) (BaseTerm.var _)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction doubleAddO hb)) ?_) ?_
 · simpa only [pindBase,doubleAddO,doubleAddF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_c2,substTerm,plug,addT,mulT] using doubleAdd_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [doubleAddO,doubleAddF,embedOpen,sindStep,subst,subst_binary,subst_c2,subst_succT,substTerm,addT,mulT] using doubleAdd_step (.var 1:Term 2) (.var 0)

theorem doubleAdd {n:Nat} (a b:Term n):Derives [] (doubleAddF a b) := by
 have h:=reopen_first _ doubleAdd_closed
 change Derives [] (doubleAddF (.var 1:Term 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases b (fun _=>a)) h
 simpa only [List.map_nil,doubleAddF,subst,subst_binary,subst_c2,substTerm,addT,mulT] using hs

theorem digit_even_add {n:Nat} (e:Bool) (a b:Term n):
 Derives [] (.eq (addT (digitT e a) (digitT false b)) (digitT e (addT a b))) := by
 cases e
 · exact doubleAdd a b
 · exact eq_trans_obj (addSuccLeft (mulT C2 a) (mulT C2 b))
      (unary_congr_obj .succ _ _ (doubleAdd a b))

theorem evenTail {n:Nat} {Γ:List (Form n)} (A i:Term n)
 (h:Derives Γ (.eq (bitT A i) C0)):
 Derives Γ (.eq (mspT A i) (digitT false (mspT A (succT i)))) := by
 apply Derives.orE (weak0 (msp_parity_obj A i))
 · exact Derives.hyp (by simp [digitT])
 · have he:Derives (.eq (mspT A i) (digitT true (mspT A (succT i)))::Γ)
       (.eq (mspT A i) (digitT true (mspT A (succT i)))):=Derives.hyp (by simp)
   have hb:=bit_digit_source true A i _ he
   exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (wcons _ h)) hb))

def addTailF {n:Nat} (q A i:Term n):Form n :=
 .imp (.le i (lenT q)) (.eq (mspT (addT A (smashT q C1)) i)
    (addT (mspT A i) (mspT (smashT q C1) i)))

def addTailO : OpenFormula 3 :=
 .imp (.le (.var 0) (lenT (.var 1)))
  (.eq (mspT (addT (.var 2) (smashT (.var 1) C1)) (.var 0))
    (addT (mspT (.var 2) (.var 0)) (mspT (smashT (.var 1) C1) (.var 0))))

theorem addTail_base {n:Nat} (q A:Term n):Derives [] (addTailF q A C0) := by
 apply Derives.impI
 exact eq_trans_obj (weak0 (msp_zero_obj (addT A (smashT q C1))))
   (eq_symm_object (eq_trans_obj (binary_congr_left .add _ _ _ (weak0 (msp_zero_obj A)))
     (binary_congr_right .add A _ _ (weak0 (msp_zero_obj (smashT q C1))))))

theorem addTail_step {n:Nat} (q A i:Term n):
 Derives [] (.imp (addTailF q A i) (addTailF q A (succT i))) := by
 apply Derives.impI;apply Derives.impI
 let S:=smashT q C1
 let Z:=addT A S
 let a:=mspT A (succT i)
 let b:=mspT S (succT i)
 let Γ:List (Form n):=[.le (succT i) (lenT q),addTailF q A i]
 have h:Derives Γ (.le (succT i) (lenT q)):=Derives.hyp (by simp [Γ])
 have hi:=succ_le_lower i (lenT q) h
 have hs:Derives Γ (strictF i (lenT q)):=Derives.andI hi (succ_le_neq _ _ h)
 have ih:Derives Γ (addTailF q A i):=Derives.hyp (by simp [Γ])
 have hEq:=Derives.impE ih hi
 have hB:=evenTail S i (smash_low_even q i hs)
 have helper (e:Bool) (hA:Derives (.eq (mspT A i) (digitT e a)::Γ) (.eq (mspT A i) (digitT e a))):
   Derives (.eq (mspT A i) (digitT e a)::Γ) (.eq (mspT Z (succT i)) (addT a b)) := by
   have hh:=eq_trans_obj (wcons _ hEq)
     (eq_trans_obj (binary_congr_left .add _ _ _ hA) (binary_congr_right .add (digitT e a) _ _ (wcons _ hB)))
   have hd:=eq_trans_obj hh (weak0 (digit_even_add e a b))
   exact eq_trans_obj (eq_symm_object (weak0 (tail_half Z i))) (digit_half_at e _ _ hd)
 apply Derives.orE (weak0 (msp_parity_obj A i))
 · exact helper false (Derives.hyp (by simp [a]))
 · exact helper true (Derives.hyp (by simp [a]))

theorem addTail_closed : Derives [] (.all (embedOpen addTailO)) := by
 have S:BaseTerm (smashT (.var 1:Term 3) C1):=baseSmash (BaseTerm.var _) (baseSucc (BaseTerm.zero _))
 have hb:BaseOpen addTailO:=BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (baseLen (BaseTerm.var _)))
   (BaseOpen.eq (baseMsp (baseAdd (BaseTerm.var _) S) (BaseTerm.var _))
      (baseAdd (baseMsp (BaseTerm.var _) (BaseTerm.var _)) (baseMsp S (BaseTerm.var _))))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addTailO hb)) ?_) ?_
 · simpa only [pindBase,addTailO,addTailF,embedOpen,instanceOf,subst,subst_binary,subst_lenT,subst_const_one,subst_const_zero,substTerm,plug,addT,mspT,smashT] using addTail_base (.var 0:Term 2) (.var 1)
 · apply Derives.allI
   simpa only [addTailO,addTailF,embedOpen,sindStep,subst,subst_binary,subst_lenT,subst_const_one,subst_succT,substTerm,addT,mspT,smashT] using addTail_step (.var 1:Term 3) (.var 2) (.var 0)

theorem addTail {n:Nat} (q A i:Term n):Derives [] (addTailF q A i) := by
 have h:=reopen_first _ addTail_closed
 change Derives [] (addTailF (.var 1:Term 3) (.var 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases i (Fin.cases q (fun _=>A))) h
 simpa only [List.map_nil,addTailF,subst,subst_binary,subst_lenT,subst_const_one,substTerm,addT,mspT,smashT] using hs

theorem append_old_bit {n:Nat} (q A i:Term n):
 Derives [] (.imp (strictF i (lenT q)) (.eq (bitT (addT A (smashT q C1)) i) (bitT A i))) := by
 apply Derives.impI
 let S:=smashT q C1
 let Z:=addT A S
 let a:=mspT A (succT i)
 let b:=mspT S (succT i)
 let Γ:List (Form n):=[strictF i (lenT q)]
 have h:Derives Γ (strictF i (lenT q)):=Derives.hyp (by simp [Γ])
 have hEq:=Derives.impE (weak0 (addTail q A i)) (Derives.andL h)
 have hB:=evenTail S i (smash_low_even q i h)
 have helper (e:Bool) (hA:Derives (.eq (mspT A i) (digitT e a)::Γ) (.eq (mspT A i) (digitT e a))):
   Derives (.eq (mspT A i) (digitT e a)::Γ) (.eq (bitT Z i) (bitT A i)) := by
   have hh:=eq_trans_obj (wcons _ hEq)
     (eq_trans_obj (binary_congr_left .add _ _ _ hA) (binary_congr_right .add (digitT e a) _ _ (wcons _ hB)))
   have hd:=eq_trans_obj hh (weak0 (digit_even_add e a b))
   exact eq_trans_obj (bit_digit_source e Z i _ hd) (eq_symm_object (bit_digit_source e A i _ hA))
 apply Derives.orE (weak0 (msp_parity_obj A i))
 · exact helper false (Derives.hyp (by simp [a]))
 · exact helper true (Derives.hyp (by simp [a]))

theorem append_top_tail {n:Nat} (q A:Term n):
 Derives [] (.imp (.eq (mspT A (lenT q)) C0) (.eq (mspT (addT A (smashT q C1)) (lenT q)) C1)) := by
 apply Derives.impI
 have h:Derives [.eq (mspT A (lenT q)) C0] (.eq (mspT A (lenT q)) C0):=Derives.hyp (by simp)
 have hEq:=Derives.impE (weak0 (addTail q A (lenT q)) (Γ:=[.eq (mspT A (lenT q)) C0])) (weak0 (refl_source _))
 have hr:=eq_trans_obj (binary_congr_left .add _ _ _ h)
   (binary_congr_right .add C0 _ _ (weak0 (smash_top_tail q)))
 exact eq_trans_obj hEq (eq_trans_obj hr (weak0 (Derives.andL (numArith_at C1))))

theorem zero_tail_len_bound {n:Nat} {Γ:List (Form n)} (A k:Term n)
 (h:Derives Γ (.eq (mspT A k) C0)):Derives Γ (.le (lenT A) k) := by
 apply Derives.orE (weak0 (total_source (lenT A) k))
 · exact Derives.hyp (by simp)
 · let Δ:=.le k (lenT A)::Γ
   have hk:Derives Δ (.le k (lenT A)):=Derives.hyp (by simp [Δ])
   apply Derives.orE (weak0 (em_obj (.eq k (lenT A))))
   · have he:Derives (.eq k (lenT A)::Δ) (.eq k (lenT A)):=Derives.hyp (by simp)
     exact replace_le_right (eq_symm_object he) (weak0 (refl_source _))
   · have hn:Derives (.not (.eq k (lenT A))::Δ) (.not (.eq k (lenT A))):=Derives.hyp (by simp)
     have hl:=Derives.impE (weak0 (tailLen A k)) (wcons (.not (.eq k (lenT A))) hk)
     exact Derives.falseE (Derives.notE (tail_nonzero A k hl hn) (wcons _ (wcons _ h)))

theorem length_fit_smash {n:Nat} (q A:Term n):
 Derives [] (.imp (.le (lenT A) (lenT q)) (strictF A (smashT q C1))) := by
 apply Derives.impI
 let S:=smashT q C1
 let H:Form n:=.le (lenT A) (lenT q)
 have h:Derives [H] H:=Derives.hyp (by simp)
 apply strict_of_notle A S
 apply Derives.notI
 have hs:Derives [.le S A,H] (.le S A):=Derives.hyp (by simp)
 have hz:=saturation_dominance S A hs
 have hz':=Derives.impE (weak0 (zeroPersist_at S (lenT A) (lenT q))) (Derives.andI (wcons _ h) hz)
 exact zero_one_false (eq_trans_obj (eq_symm_object hz') (weak0 (smash_top_tail q)))

def doubleSelfF {n:Nat} (a:Term n):Form n :=
 .eq (mulT C2 a) (addT a a)
def doubleSelfO : OpenFormula 1 :=
 .eq (mulT C2 (.var 0)) (addT (.var 0) (.var 0))

theorem doubleSelf_step {n:Nat} (a:Term n) :
 Derives [] (.imp (doubleSelfF a) (doubleSelfF (succT a))) := by
 apply Derives.impI
 let H:=doubleSelfF a
 have h:Derives [H] H:=Derives.hyp (by simp)
 have h0:=eq_trans_obj (weak0 (double_succ_obj a) (Γ:=[H]))
   (unary_congr_obj .succ _ _ (unary_congr_obj .succ _ _ h))
 have h1:=eq_trans_obj (weak0 (add_succ_obj (succT a) a) (Γ:=[H]))
   (unary_congr_obj .succ _ _ (weak0 (addSuccLeft a a)))
 exact eq_trans_obj h0 (eq_symm_object h1)

theorem doubleSelf_closed : Derives [] (.all (embedOpen doubleSelfO)) := by
 have hb:BaseOpen doubleSelfO:=BaseOpen.eq
   (baseMul (baseSucc (baseSucc (BaseTerm.zero _))) (BaseTerm.var _))
   (baseAdd (BaseTerm.var _) (BaseTerm.var _))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction doubleSelfO hb)) ?_) ?_
 · simpa only [pindBase,doubleSelfO,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_c2,substTerm,plug,mulT,addT] using
     (eq_trans_obj (mul_zero_obj (C2:Term 0)) (eq_symm_object (add_zero_obj C0)))
 · apply Derives.allI
   simpa only [doubleSelfO,doubleSelfF,embedOpen,sindStep,subst,subst_binary,subst_c2,subst_succT,substTerm,mulT,addT] using doubleSelf_step (.var 0:Term 1)

theorem doubleSelf {n:Nat} (a:Term n):Derives [] (doubleSelfF a) := by
 have h:=reopen_first _ doubleSelf_closed
 change Derives [] (doubleSelfF (.var 0:Term 1)) at h
 have hs:=Derives.sub (fun _=>a) h
 simpa only [List.map_nil,doubleSelfF,subst,subst_binary,subst_c2,substTerm,mulT,addT] using hs

theorem append_cap {n:Nat} (q A:Term n):
 Derives [] (.imp (.eq (mspT A (lenT q)) C0)
   (.le (addT A (smashT q C1)) (mulT C2 (smashT q C1)))) := by
 apply Derives.impI
 let H:Form n:=.eq (mspT A (lenT q)) C0
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hf:=zero_tail_len_bound A (lenT q) h
 have hs:=Derives.andL (Derives.impE (weak0 (length_fit_smash q A)) hf)
 have hb:=add_mono A (smashT q C1) (smashT q C1) (smashT q C1) hs (weak0 (refl_source _))
 exact replace_le_right (eq_symm_object (weak0 (doubleSelf (smashT q C1)))) hb

theorem append_top_bit {n:Nat} (q A:Term n):
 Derives [] (.imp (.eq (mspT A (lenT q)) C0)
   (.eq (bitT (addT A (smashT q C1)) (lenT q)) C1)) := by
 apply Derives.impI
 have h:Derives [.eq (mspT A (lenT q)) C0] (.eq (mspT A (lenT q)) C0):=Derives.hyp (by simp)
 have he:=Derives.impE (weak0 (append_top_tail q A)) h
 have ht:=unary_congr_obj bit0Code _ _ he
 have hh:=Derives.sub (Fin.elim0 : Sub 0 n) bit_one_ground
 have h1:Derives [] (.eq (unary bit0Code (C1:Term n)) C1):=by
   simpa only [List.map_nil,subst,subst_unary,subst_const_one] using hh
 exact eq_trans_obj ht (weak0 h1)

theorem archived_append_old (q A i:Term 3):
 Archived.PrintedProvable (Archived.closeAll (.imp (strictF i (lenT q))
   (.eq (bitT (addT A (smashT q C1)) i) (bitT A i)))) :=
 exact_archived_transfer _ (append_old_bit q A i)
theorem archived_append_top (q A:Term 2):
 Archived.PrintedProvable (Archived.closeAll (.imp (.eq (mspT A (lenT q)) C0)
   (.eq (bitT (addT A (smashT q C1)) (lenT q)) C1))) :=
 exact_archived_transfer _ (append_top_bit q A)
theorem archived_append_cap (q A:Term 2):
 Archived.PrintedProvable (Archived.closeAll (.imp (.eq (mspT A (lenT q)) C0)
   (.le (addT A (smashT q C1)) (mulT C2 (smashT q C1))))) :=
 exact_archived_transfer _ (append_cap q A)

#print axioms doubleSelf
#print axioms append_cap
#print axioms append_top_bit
#print axioms archived_append_old
#print axioms archived_append_top
#print axioms archived_append_cap
#print axioms zero_tail_len_bound
#print axioms length_fit_smash
#print axioms doubleAdd
#print axioms digit_even_add
#print axioms evenTail
#print axioms addTail
#print axioms append_old_bit
#print axioms append_top_tail
end
end Z2163
