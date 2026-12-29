import Z2163base
namespace Z2163
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154
noncomputable section
set_option maxHeartbeats 6000000

theorem baseSucc {n:Nat} {a:Term n} (h:BaseTerm a):BaseTerm (succT a) :=
 BaseTerm.succ _ (fun _=>h)
theorem baseLen {n:Nat} {a:Term n} (h:BaseTerm a):BaseTerm (lenT a) :=
 BaseTerm.len _ (fun _=>h)
theorem baseMsp {n:Nat} {a b:Term n} (ha:BaseTerm a) (hb:BaseTerm b):BaseTerm (mspT a b) := by
 apply BaseTerm.msp;intro j;cases j using Fin.cases
 · exact ha
 · exact hb
theorem baseSmash {n:Nat} {a b:Term n} (ha:BaseTerm a) (hb:BaseTerm b):BaseTerm (smashT a b) := by
 apply BaseTerm.smash;intro j;cases j using Fin.cases
 · exact ha
 · exact hb

def addSuccLeftF {n:Nat} (a b:Term n):Form n :=
 .eq (addT (succT a) b) (succT (addT a b))
def addSuccLeftO : OpenFormula 2 :=
 .eq (addT (succT (.var 1)) (.var 0)) (succT (addT (.var 1) (.var 0)))

theorem addSuccLeft_base {n:Nat} (a:Term n):Derives [] (addSuccLeftF a C0) :=
 eq_trans_obj (add_zero_obj (succT a)) (eq_symm_object (unary_congr_obj .succ _ _ (add_zero_obj a)))

theorem addSuccLeft_step {n:Nat} (a b:Term n):
 Derives [] (.imp (addSuccLeftF a b) (addSuccLeftF a (succT b))) := by
 apply Derives.impI
 have h:Derives [addSuccLeftF a b] (addSuccLeftF a b):=Derives.hyp (by simp)
 exact eq_trans_obj (weak0 (add_succ_obj (succT a) b))
   (eq_trans_obj (unary_congr_obj .succ _ _ h)
    (eq_symm_object (unary_congr_obj .succ _ _ (weak0 (add_succ_obj a b)))))

theorem addSuccLeft_closed : Derives [] (.all (embedOpen addSuccLeftO)) := by
 have hbase:BaseOpen addSuccLeftO:=
  BaseOpen.eq (baseAdd (baseSucc (BaseTerm.var _)) (BaseTerm.var _))
    (baseSucc (baseAdd (BaseTerm.var _) (BaseTerm.var _)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addSuccLeftO hbase)) ?_) ?_
 · simpa only [pindBase,addSuccLeftO,addSuccLeftF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,substTerm,plug,addT,subst_succT]
      using addSuccLeft_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [addSuccLeftO,addSuccLeftF,embedOpen,sindStep,subst,subst_binary,subst_succT,substTerm,addT]
      using addSuccLeft_step (.var 1:Term 2) (.var 0)

theorem addSuccLeft {n:Nat} (a b:Term n):Derives [] (addSuccLeftF a b) := by
 have h:=reopen_first _ addSuccLeft_closed
 change Derives [] (addSuccLeftF (.var 1:Term 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases b (fun _=>a)) h
 simpa only [List.map_nil,addSuccLeftF,subst,subst_binary,subst_succT,substTerm,addT] using hs

theorem tail_half {n:Nat} (q i:Term n):Derives [] (.eq (mspT (mspT q i) C1) (mspT q (succT i))) := by
 apply Derives.orE (msp_parity_obj q i)
 · exact digit_half_at false _ _ (Derives.hyp (by simp [digitT]))
 · exact digit_half_at true _ _ (Derives.hyp (by simp [digitT]))

theorem smashT_eq {n:Nat} (a b:Term n):smashT a b=sh a b := by
 unfold smashT binary sh
 congr;funext j;cases j using Fin.cases
 · rfl
 · rename_i i
   have hi:i=0:=by apply Fin.ext;omega
   subst i;rfl

theorem smashZero {n:Nat}:Derives [] (.eq (smashT (C0:Term n) C1) C1) := by
 have h:Derives [] (embedOpen (.eq (sh z one) one : OpenFormula 2)):=Derives.ax (Ax.base _ (by simp [basic12]))
 have hh:Derives [] (.eq (smashT (C0:Term 2) C1) C1):=by rw [smashT_eq];exact h
 have hs:=Derives.sub (fun _=>(C0:Term n)) hh
 simpa only [List.map_nil,subst,substTerm,subst_const_zero,subst_const_one,smashT,subst_binary] using hs

theorem smashHalf {n:Nat} (q:Term n):Derives [] (.imp (.not (.eq q C0))
 (.eq (smashT q C1) (mulT C2 (smashT (mspT q C1) C1)))) := by
 have h:Derives [] (embedOpen (.imp (.not (.eq x z))
     (.and (.eq (sh x one) (mul two (sh (ms x one) one)))
      (.eq (sh y x) (mul (sh y one) (sh y (ms x one))))))) :=
   Derives.ax (Ax.base _ (by simp [basic12]))
 have hh:Derives [] (.imp (.not (.eq x C0))
     (.and (.eq (smashT x C1) (mulT C2 (smashT (mspT x C1) C1)))
       (.eq (smashT y x) (mulT (smashT y C1) (smashT y (mspT x C1)))))) := by
   simp only [smashT_eq,mulT_eq,msT_eq]
   exact h
 have hs:=Derives.sub (fun _=>q) hh
 have h1:Derives [] (.imp (.not (.eq q C0))
      (.and (.eq (smashT q C1) (mulT C2 (smashT (mspT q C1) C1)))
      (.eq (smashT q q) (mulT (smashT q C1) (smashT q (mspT q C1)))))) := by
   simpa only [List.map_nil,subst,substTerm,x,y,subst_const_zero,subst_const_one,subst_c2,smashT,mspT,mulT,subst_binary] using hs
 apply Derives.impI
 exact Derives.andL (Derives.impE (weak0 h1) (Derives.hyp (by simp)))

def tailLenF {n:Nat} (q i:Term n):Form n :=
 .imp (.le i (lenT q)) (.eq (lenT q) (addT i (lenT (mspT q i))))

def tailLenO : OpenFormula 2 :=
 .imp (.le (.var 0) (lenT (.var 1)))
   (.eq (lenT (.var 1)) (addT (.var 0) (lenT (mspT (.var 1) (.var 0)))))

theorem tailLen_base {n:Nat} (q:Term n):Derives [] (tailLenF q C0) := by
 apply Derives.impI
 have h:=binary_congr_right .add C0 _ _ (unary_congr_obj .len _ _ (weak0 (msp_zero_obj q) (Γ:=[.le C0 (lenT q)])))
 have h0:Derives [(.le C0 (lenT q))] (.eq (addT C0 (lenT q)) (lenT q)) :=
   weak0 (Derives.andL (numArith_at (lenT q)))
 exact eq_symm_object (eq_trans_obj h h0)

theorem tail_nonzero {n:Nat} {Γ:List (Form n)} (q i:Term n)
 (hl:Derives Γ (.eq (lenT q) (addT i (lenT (mspT q i)))))
 (hn:Derives Γ (.not (.eq i (lenT q)))) : Derives Γ (.not (.eq (mspT q i) C0)) := by
 apply Derives.notI
 have hz:Derives (.eq (mspT q i) C0::Γ) (.eq (mspT q i) C0):=Derives.hyp (by simp)
 have hh:=eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj)
 have he:=eq_trans_obj (wcons _ hl) (eq_trans_obj (binary_congr_right .add i _ _ hh) (weak0 (add_zero_obj i)))
 exact Derives.notE (wcons _ hn) (eq_symm_object he)

theorem tailLen_step {n:Nat} (q i:Term n):
 Derives [] (.imp (tailLenF q i) (tailLenF q (succT i))) := by
 apply Derives.impI;apply Derives.impI
 let Γ:List (Form n):=[.le (succT i) (lenT q),tailLenF q i]
 have h:Derives Γ (.le (succT i) (lenT q)):=Derives.hyp (by simp [Γ])
 have ih:Derives Γ (tailLenF q i):=Derives.hyp (by simp [Γ])
 have hl:=Derives.impE ih (succ_le_lower i (lenT q) h)
 have hn:=tail_nonzero q i hl (succ_le_neq _ _ h)
 have hLen:=Derives.impE (weak0 (len_half_obj (mspT q i))) hn
 have hOld:=eq_trans_obj hl (binary_congr_right .add i _ _ hLen)
 have hNew:=unary_congr_obj .len _ _ (weak0 (tail_half q i) (Γ:=Γ))
 have hS:=eq_trans_obj hOld (weak0 (add_succ_obj i (lenT (mspT (mspT q i) C1))))
 have hR2:=eq_trans_obj (binary_congr_right .add (succT i) _ _ (eq_symm_object hNew))
    (weak0 (addSuccLeft i (lenT (mspT (mspT q i) C1))))
 exact eq_trans_obj hS (eq_symm_object hR2)

theorem tailLen_closed : Derives [] (.all (embedOpen tailLenO)) := by
 have hb:BaseOpen tailLenO:=BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (baseLen (BaseTerm.var _)))
   (BaseOpen.eq (baseLen (BaseTerm.var _)) (baseAdd (BaseTerm.var _) (baseLen (baseMsp (BaseTerm.var _) (BaseTerm.var _)))))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction tailLenO hb)) ?_) ?_
 · simpa only [pindBase,tailLenO,tailLenF,embedOpen,instanceOf,subst,subst_binary,subst_lenT,subst_const_zero,substTerm,plug,addT,mspT] using tailLen_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [tailLenO,tailLenF,embedOpen,sindStep,subst,subst_binary,subst_lenT,subst_succT,substTerm,addT,mspT] using tailLen_step (.var 1:Term 2) (.var 0)

theorem tailLen {n:Nat} (q i:Term n):Derives [] (tailLenF q i) := by
 have h:=reopen_first _ tailLen_closed
 change Derives [] (tailLenF (.var 1:Term 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases i (fun _=>q)) h
 simpa only [List.map_nil,tailLenF,subst,subst_binary,subst_lenT,substTerm,addT,mspT] using hs

def smashTailF {n:Nat} (q i:Term n):Form n :=
 .imp (.le i (lenT q)) (.eq (mspT (smashT q C1) i) (smashT (mspT q i) C1))
def smashTailO : OpenFormula 2 :=
 .imp (.le (.var 0) (lenT (.var 1)))
   (.eq (mspT (smashT (.var 1) C1) (.var 0)) (smashT (mspT (.var 1) (.var 0)) C1))

theorem smashTail_base {n:Nat} (q:Term n):Derives [] (smashTailF q C0) := by
 apply Derives.impI
 exact eq_trans_obj (weak0 (msp_zero_obj (smashT q C1)))
   (eq_symm_object (binary_congr_left .smash _ _ _ (weak0 (msp_zero_obj q))))

theorem smashTail_step {n:Nat} (q i:Term n):
 Derives [] (.imp (smashTailF q i) (smashTailF q (succT i))) := by
 apply Derives.impI;apply Derives.impI
 let Γ:List (Form n):=[.le (succT i) (lenT q),smashTailF q i]
 have h:Derives Γ (.le (succT i) (lenT q)):=Derives.hyp (by simp [Γ])
 have hi:=succ_le_lower i (lenT q) h
 have ih:Derives Γ (smashTailF q i):=Derives.hyp (by simp [Γ])
 have hp:=Derives.impE ih hi
 have hl:=Derives.impE (weak0 (tailLen q i)) hi
 have hn:=tail_nonzero q i hl (succ_le_neq _ _ h)
 have hsm:=Derives.impE (weak0 (smashHalf (mspT q i))) hn
 have he:=eq_trans_obj hp hsm
 have hh:=digit_half_at false (mspT (smashT q C1) i) (smashT (mspT (mspT q i) C1) C1) he
 exact eq_trans_obj (eq_symm_object (weak0 (tail_half (smashT q C1) i)))
   (eq_trans_obj hh (binary_congr_left .smash _ _ _ (weak0 (tail_half q i))))

theorem smashTail_closed : Derives [] (.all (embedOpen smashTailO)) := by
 have h1:BaseTerm (C1:Term 2):=baseSucc (BaseTerm.zero _)
 have hb:BaseOpen smashTailO:=BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (baseLen (BaseTerm.var _)))
   (BaseOpen.eq (baseMsp (baseSmash (BaseTerm.var _) h1) (BaseTerm.var _))
     (baseSmash (baseMsp (BaseTerm.var _) (BaseTerm.var _)) h1))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction smashTailO hb)) ?_) ?_
 · simpa only [pindBase,smashTailO,smashTailF,embedOpen,instanceOf,subst,subst_binary,subst_lenT,subst_const_zero,subst_const_one,substTerm,plug,mspT,smashT] using smashTail_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [smashTailO,smashTailF,embedOpen,sindStep,subst,subst_binary,subst_lenT,subst_const_one,subst_succT,substTerm,mspT,smashT] using smashTail_step (.var 1:Term 2) (.var 0)

theorem smashTail {n:Nat} (q i:Term n):Derives [] (smashTailF q i) := by
 have h:=reopen_first _ smashTail_closed
 change Derives [] (smashTailF (.var 1:Term 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases i (fun _=>q)) h
 simpa only [List.map_nil,smashTailF,subst,subst_binary,subst_lenT,subst_const_one,substTerm,mspT,smashT] using hs

theorem smash_low_even {n:Nat} {Γ:List (Form n)} (q i:Term n)
 (h:Derives Γ (strictF i (lenT q))) :
 Derives Γ (.eq (bitT (smashT q C1) i) C0) := by
 have hi:=Derives.andL h
 have hl:=Derives.impE (weak0 (tailLen q i)) hi
 have hn:=tail_nonzero q i hl (Derives.andR h)
 have hs:=Derives.impE (weak0 (smashTail q i)) hi
 have hm:=Derives.impE (weak0 (smashHalf (mspT q i))) hn
 exact bit_digit_source false _ _ _ (eq_trans_obj hs hm)

theorem smash_top_tail {n:Nat} (q:Term n):
 Derives [] (.eq (mspT (smashT q C1) (lenT q)) C1) := by
 have h:=Derives.impE (smashTail q (lenT q)) (refl_source _)
 exact eq_trans_obj h (eq_trans_obj (binary_congr_left .smash _ _ _ (self_saturation_source q)) smashZero)

#print axioms addSuccLeft
#print axioms tail_half
#print axioms smashZero
#print axioms smashHalf
#print axioms tailLen
#print axioms tail_nonzero
#print axioms smashTail
#print axioms smash_low_even
#print axioms smash_top_tail
end
end Z2163
