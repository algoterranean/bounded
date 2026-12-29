import Append
namespace Z2163
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154
noncomputable section
set_option maxHeartbeats 6000000

def mulDoubleF {n:Nat} (a b:Term n):Form n :=
 .eq (mulT (mulT C2 a) b) (mulT C2 (mulT a b))
def mulDoubleO : OpenFormula 2 :=
 .eq (mulT (mulT C2 (.var 1)) (.var 0)) (mulT C2 (mulT (.var 1) (.var 0)))

theorem mulDouble_base {n:Nat} (a:Term n):Derives [] (mulDoubleF a C0) := by
 exact eq_trans_obj (mul_zero_obj _) (eq_symm_object (eq_trans_obj
   (binary_congr_right .mul C2 _ _ (mul_zero_obj a)) (mul_zero_obj _)))

theorem mulDouble_step {n:Nat} (a b:Term n):
 Derives [] (.imp (mulDoubleF a b) (mulDoubleF a (succT b))) := by
 apply Derives.impI
 let H:=mulDoubleF a b
 have h:Derives [H] H:=Derives.hyp (by simp)
 have h0:=eq_trans_obj (weak0 (mul_succ_obj (mulT C2 a) b))
   (binary_congr_left .add _ _ _ h)
 have h1:=weak0 (doubleAdd (mulT a b) a) (Γ:=[H])
 have h2:=binary_congr_right .mul C2 _ _ (weak0 (mul_succ_obj a b) (Γ:=[H]))
 exact eq_trans_obj h0 (eq_trans_obj h1 (eq_symm_object h2))

theorem mulDouble_closed : Derives [] (.all (embedOpen mulDoubleO)) := by
 have h2:BaseTerm (C2:Term 2):=baseSucc (baseSucc (BaseTerm.zero _))
 have hb:BaseOpen mulDoubleO:=BaseOpen.eq
   (baseMul (baseMul h2 (BaseTerm.var _)) (BaseTerm.var _))
   (baseMul h2 (baseMul (BaseTerm.var _) (BaseTerm.var _)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulDoubleO hb)) ?_) ?_
 · simpa only [pindBase,mulDoubleO,mulDoubleF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_c2,substTerm,plug,mulT] using mulDouble_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [mulDoubleO,mulDoubleF,embedOpen,sindStep,subst,subst_binary,subst_c2,subst_succT,substTerm,mulT] using mulDouble_step (.var 1:Term 2) (.var 0)

theorem mulDouble {n:Nat} (a b:Term n):Derives [] (mulDoubleF a b) := by
 have h:=reopen_first _ mulDouble_closed
 change Derives [] (mulDoubleF (.var 1:Term 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases b (fun _=>a)) h
 simpa only [List.map_nil,mulDoubleF,subst,subst_binary,subst_c2,substTerm,mulT] using hs

def shifted {n:Nat} (q X:Term n):Term n := mulT (smashT q C1) X

def shiftTailF {n:Nat} (q X i:Term n):Form n :=
 .imp (.le i (lenT q)) (.eq (mspT (shifted q X) i) (shifted (mspT q i) X))
def shiftTailO : OpenFormula 3 :=
 .imp (.le (.var 0) (lenT (.var 1)))
   (.eq (mspT (shifted (.var 1) (.var 2)) (.var 0)) (shifted (mspT (.var 1) (.var 0)) (.var 2)))

theorem shiftTail_base {n:Nat} (q X:Term n):Derives [] (shiftTailF q X C0) := by
 apply Derives.impI
 exact eq_trans_obj (weak0 (msp_zero_obj (shifted q X)))
    (eq_symm_object (binary_congr_left .mul _ _ _ (binary_congr_left .smash _ _ _ (weak0 (msp_zero_obj q)))))

theorem shiftTail_step {n:Nat} (q X i:Term n):
 Derives [] (.imp (shiftTailF q X i) (shiftTailF q X (succT i))) := by
 apply Derives.impI;apply Derives.impI
 let Γ:List (Form n):=[.le (succT i) (lenT q),shiftTailF q X i]
 have h:Derives Γ (.le (succT i) (lenT q)):=Derives.hyp (by simp [Γ])
 have hi:=succ_le_lower i (lenT q) h
 have ih:Derives Γ (shiftTailF q X i):=Derives.hyp (by simp [Γ])
 have hp:=Derives.impE ih hi
 have hl:=Derives.impE (weak0 (tailLen q i)) hi
 have hn:=tail_nonzero q i hl (succ_le_neq _ _ h)
 have hsm:=Derives.impE (weak0 (smashHalf (mspT q i))) hn
 have h1:=binary_congr_left .mul _ _ X hsm
 have h2:=weak0 (mulDouble (smashT (mspT (mspT q i) C1) C1) X) (Γ:=Γ)
 have he:=eq_trans_obj hp (eq_trans_obj h1 h2)
 have hh:=digit_half_at false (mspT (shifted q X) i) (shifted (mspT (mspT q i) C1) X) he
 exact eq_trans_obj (eq_symm_object (weak0 (tail_half (shifted q X) i)))
   (eq_trans_obj hh (binary_congr_left .mul _ _ _ (binary_congr_left .smash _ _ _ (weak0 (tail_half q i)))))

theorem shiftTail_closed : Derives [] (.all (embedOpen shiftTailO)) := by
 have c1:BaseTerm (C1:Term 3):=baseSucc (BaseTerm.zero _)
 have hb:BaseOpen shiftTailO:=BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (baseLen (BaseTerm.var _)))
   (BaseOpen.eq (baseMsp (baseMul (baseSmash (BaseTerm.var _) c1) (BaseTerm.var _)) (BaseTerm.var _))
     (baseMul (baseSmash (baseMsp (BaseTerm.var _) (BaseTerm.var _)) c1) (BaseTerm.var _)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction shiftTailO hb)) ?_) ?_
 · simpa only [pindBase,shiftTailO,shiftTailF,shifted,embedOpen,instanceOf,subst,subst_binary,subst_lenT,subst_const_zero,subst_const_one,substTerm,plug,mspT,smashT,mulT] using shiftTail_base (.var 0:Term 2) (.var 1)
 · apply Derives.allI
   simpa only [shiftTailO,shiftTailF,shifted,embedOpen,sindStep,subst,subst_binary,subst_lenT,subst_const_one,subst_succT,substTerm,mspT,smashT,mulT] using shiftTail_step (.var 1:Term 3) (.var 2) (.var 0)

theorem shiftTail {n:Nat} (q X i:Term n):Derives [] (shiftTailF q X i) := by
 have h:=reopen_first _ shiftTail_closed
 change Derives [] (shiftTailF (.var 1:Term 3) (.var 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases i (Fin.cases q (fun _=>X))) h
 simpa only [List.map_nil,shiftTailF,shifted,subst,subst_binary,subst_lenT,subst_const_one,substTerm,mspT,smashT,mulT] using hs

theorem shifted_top {n:Nat} (q X:Term n):
 Derives [] (.eq (mspT (shifted q X) (lenT q)) X) := by
 have h:=Derives.impE (shiftTail q X (lenT q)) (refl_source _)
 have h1:=binary_congr_left .mul _ _ X (eq_trans_obj
   (binary_congr_left .smash _ _ _ (self_saturation_source q)) smashZero)
 exact eq_trans_obj h (eq_trans_obj h1 (Derives.andR (Derives.andR (numArith_at X))))

theorem shiftLen {n:Nat} (q X:Term n):
 Derives [] (.imp (.not (.eq X C0)) (.eq (lenT (shifted q X)) (addT (lenT q) (lenT X)))) := by
 apply Derives.impI
 let H:Form n:=.not (.eq X C0)
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hn:Derives [H] (.not (.eq (mspT (shifted q X) (lenT q)) C0)):=by
   apply Derives.notI
   have hz:Derives (.eq (mspT (shifted q X) (lenT q)) C0::[H]) (.eq (mspT (shifted q X) (lenT q)) C0):=Derives.hyp (by simp)
   exact Derives.notE (wcons _ h) (eq_trans_obj (eq_symm_object (weak0 (shifted_top q X))) hz)
 have hi:Derives [H] (.le (lenT q) (lenT (shifted q X))) := by
   apply Derives.orE (weak0 (total_source (lenT q) (lenT (shifted q X))))
   · exact Derives.hyp (by simp)
   · have hh:Derives (.le (lenT (shifted q X)) (lenT q)::[H]) (.le (lenT (shifted q X)) (lenT q)):=Derives.hyp (by simp)
     have hz:=Derives.impE (weak0 (beyond_source (shifted q X) (lenT q))) hh
     exact Derives.falseE (Derives.notE (wcons _ hn) hz)
 have hl:=Derives.impE (weak0 (tailLen (shifted q X) (lenT q))) hi
 exact eq_trans_obj hl (binary_congr_right .add _ _ _ (unary_congr_obj .len _ _ (weak0 (shifted_top q X))))

def shiftedSmashF {n:Nat} (q X:Term n):Form n :=
 .imp (.not (.eq X C0)) (.eq (smashT (shifted q X) C1) (mulT (smashT q C1) (smashT X C1)))

theorem shiftedSmash_base {n:Nat} (X:Term n):Derives [] (shiftedSmashF C0 X) := by
 apply Derives.impI
 have he:Derives [.not (.eq X C0)] (.eq (shifted C0 X) X):=
   eq_trans_obj (binary_congr_left .mul _ _ _ (weak0 smashZero))
     (weak0 (Derives.andR (Derives.andR (numArith_at X))))
 have hr:Derives [.not (.eq X C0)] (.eq (mulT (smashT C0 C1) (smashT X C1)) (smashT X C1)):=
   eq_trans_obj (binary_congr_left .mul _ _ _ (weak0 smashZero))
     (weak0 (Derives.andR (Derives.andR (numArith_at (smashT X C1)))))
 exact eq_trans_obj (binary_congr_left .smash _ _ _ he) (eq_symm_object hr)

theorem shifted_nonzero {n:Nat} {Γ:List (Form n)} (q X:Term n)
 (h:Derives Γ (.not (.eq X C0))):Derives Γ (.not (.eq (shifted q X) C0)) := by
 apply Derives.notI
 have hz:Derives (.eq (shifted q X) C0::Γ) (.eq (shifted q X) C0):=Derives.hyp (by simp)
 have hb:=Derives.impE (weak0 (beyond_source C0 (lenT q)) (Γ:=[.eq (shifted q X) C0]++Γ)) (replace_le_left (eq_symm_object (weak0 len_zero_obj)) (weak0 (zero_le_term _)))
 have he:=eq_trans_obj (eq_symm_object (weak0 (shifted_top q X))) (eq_trans_obj (binary_congr_left .msp _ _ _ hz) hb)
 exact Derives.notE (wcons _ h) he

theorem shiftedSmash_half {n:Nat} (q X:Term n):
 Derives [] (.imp (shiftedSmashF (mspT q C1) X) (shiftedSmashF q X)) := by
 apply Derives.impI;apply Derives.impI
 let I:=shiftedSmashF (mspT q C1) X
 let Γ:List (Form n):=[.not (.eq X C0),I]
 have h:Derives Γ (.not (.eq X C0)):=Derives.hyp (by simp [Γ])
 have ih:Derives Γ I:=Derives.hyp (by simp [Γ])
 apply Derives.orE (weak0 (em_obj (.eq q C0)))
 · have hz:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
   have h0:=Derives.impE (weak0 (shiftedSmash_base X)) (wcons (.eq q C0) h)
   have he:=binary_congr_left .mul _ _ X (binary_congr_left .smash q C0 C1 hz)
   have hr:=binary_congr_left .mul _ _ (smashT X C1) (binary_congr_left .smash q C0 C1 hz)
   exact eq_trans_obj (binary_congr_left .smash _ _ _ he) (eq_trans_obj h0 (eq_symm_object hr))
 · let Δ:=.not (.eq q C0)::Γ
   have hq:Derives Δ (.not (.eq q C0)):=Derives.hyp (by simp [Δ])
   let p:=mspT q C1
   have hs:=Derives.impE (weak0 (smashHalf q)) hq
   have hmul:=eq_trans_obj (binary_congr_left .mul _ _ X hs) (weak0 (mulDouble (smashT p C1) X))
   have hhalf:=digit_half_at false (shifted q X) (shifted p X) hmul
   have hn:=shifted_nonzero q X (wcons (.not (.eq q C0)) h)
   have hsm:=Derives.impE (weak0 (smashHalf (shifted q X))) hn
   have hl:=eq_trans_obj hsm (binary_congr_right .mul C2 _ _ (binary_congr_left .smash _ _ _ hhalf))
   have hi:=Derives.impE (wcons (.not (.eq q C0)) ih) (wcons (.not (.eq q C0)) h)
   have hr:=eq_trans_obj (binary_congr_left .mul _ _ (smashT X C1) hs)
      (weak0 (mulDouble (smashT p C1) (smashT X C1)))
   exact eq_trans_obj hl (eq_trans_obj (binary_congr_right .mul C2 _ _ hi) (eq_symm_object hr))

def shiftedSmashO : OpenFormula 2 :=
 .imp (.not (.eq (.var 1) C0)) (.eq (smashT (shifted (.var 0) (.var 1)) C1)
    (mulT (smashT (.var 0) C1) (smashT (.var 1) C1)))

theorem shiftedSmash_paid : Derives [] (.all (embedOpen shiftedSmashO)) := by
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction shiftedSmashO)) ?_) ?_
 · simpa only [pindBase,shiftedSmashO,shiftedSmashF,shifted,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_const_one,substTerm,plug,smashT,mulT] using shiftedSmash_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [shiftedSmashO,shiftedSmashF,shifted,embedOpen,pindParent,subst,subst_binary,subst_const_zero,subst_const_one,substTerm,←msT_eq,mspT,smashT,mulT,Fin.cases_zero,Fin.cases_succ] using shiftedSmash_half (.var 0:Term 2) (.var 1)

theorem shiftedSmash {n:Nat} (q X:Term n):Derives [] (shiftedSmashF q X) := by
 have h:=reopen_first _ shiftedSmash_paid
 change Derives [] (shiftedSmashF (.var 0:Term 2) (.var 1)) at h
 have hs:=Derives.sub (Fin.cases q (fun _=>X)) h
 simpa only [List.map_nil,shiftedSmashF,shifted,subst,subst_binary,subst_const_zero,subst_const_one,substTerm,smashT,mulT] using hs

def combined {n:Nat} (q p:Term n):Term n :=
 chooseT (eqT p C0) q (shifted q p)

theorem mulOneRight {n:Nat} (a:Term n):Derives [] (.eq (mulT a C1) a) :=
 eq_trans_obj (mul_succ_obj a C0)
   (eq_trans_obj (binary_congr_left .add _ _ _ (mul_zero_obj a)) (Derives.andL (numArith_at a)))

theorem combined_zero {n:Nat} {Γ:List (Form n)} (q p:Term n) (h:Derives Γ (.eq p C0)):
 Derives Γ (.eq (combined q p) q) :=
 choose_numeric_from true _ _ _ (Derives.impE (Derives.andR (weak0 (eqCorrect_source p C0))) h)

theorem combined_nonzero {n:Nat} {Γ:List (Form n)} (q p:Term n) (h:Derives Γ (.not (.eq p C0))):
 Derives Γ (.eq (combined q p) (shifted q p)) :=
 choose_numeric_from false _ _ _ (eqCode_false_neq p C0 h)

theorem combined_exact {n:Nat} (q p:Term n):
 Derives [] (.and (.eq (lenT (combined q p)) (addT (lenT q) (lenT p)))
   (.eq (smashT (combined q p) C1) (mulT (smashT q C1) (smashT p C1)))) := by
 apply Derives.orE (em_obj (.eq p C0))
 · have h:Derives [.eq p C0] (.eq p C0):=Derives.hyp (by simp)
   have hc:=combined_zero q p h
   have hp:=eq_trans_obj (unary_congr_obj .len _ _ h) (weak0 len_zero_obj)
   have hs:=eq_trans_obj (binary_congr_left .smash _ _ _ h) (weak0 smashZero)
   exact Derives.andI
     (eq_trans_obj (unary_congr_obj .len _ _ hc) (eq_symm_object
        (eq_trans_obj (binary_congr_right .add (lenT q) _ _ hp) (weak0 (add_zero_obj _)))))
     (eq_trans_obj (binary_congr_left .smash _ _ _ hc) (eq_symm_object
        (eq_trans_obj (binary_congr_right .mul (smashT q C1) _ _ hs) (weak0 (mulOneRight _)))))
 · have h:Derives [.not (.eq p C0)] (.not (.eq p C0)):=Derives.hyp (by simp)
   have hc:=combined_nonzero q p h
   exact Derives.andI
      (eq_trans_obj (unary_congr_obj .len _ _ hc) (Derives.impE (weak0 (shiftLen q p)) h))
      (eq_trans_obj (binary_congr_left .smash _ _ _ hc) (Derives.impE (weak0 (shiftedSmash q p)) h))

def weight {n:Nat} (q p:Term n):Term n := mulT (smashT q C1) (smashT p C1)
def pos {n:Nat} (q p:Term n):Term n := addT (lenT q) (lenT p)
def appendWeight {n:Nat} (q p A:Term n) (e:Bool):Term n :=
 addT A (mulT (cv e) (weight q p))

theorem weighted_append {n:Nat} (q p A i:Term n):
 Derives [] (.imp (strictF i (pos q p))
    (.eq (bitT (addT A (weight q p)) i) (bitT A i))) := by
 apply Derives.impI
 have h:Derives [strictF i (pos q p)] (strictF i (pos q p)):=Derives.hyp (by simp)
 have hc:=weak0 (combined_exact q p) (Γ:=[strictF i (pos q p)])
 have hlen:=Derives.andL hc
 have hstrict:=strict_transport _ _ _ _ (Derives.eqRefl i) (eq_symm_object hlen) h
 have he:=Derives.impE (weak0 (append_old_bit (combined q p) A i)) hstrict
 have hw:=binary_congr_right .add A _ _ (Derives.andR hc)
 exact eq_trans_obj (eq_symm_object (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i hw))) he

theorem weighted_top {n:Nat} (q p A:Term n):
 Derives [] (.imp (.eq (mspT A (pos q p)) C0)
    (.eq (bitT (addT A (weight q p)) (pos q p)) C1)) := by
 apply Derives.impI
 have h:Derives [.eq (mspT A (pos q p)) C0] (.eq (mspT A (pos q p)) C0):=Derives.hyp (by simp)
 have hc:=weak0 (combined_exact q p) (Γ:=[.eq (mspT A (pos q p)) C0])
 have hlen:=Derives.andL hc
 have he:=eq_trans_obj (binary_congr_right .msp A _ _ hlen) h
 have hbit:=Derives.impE (weak0 (append_top_bit (combined q p) A)) he
 have hw:=binary_congr_right .add A _ _ (Derives.andR hc)
 have h1:=binary_congr_left .msp _ _ (lenT (combined q p)) hw
 have h2:=binary_congr_right .msp (addT A (weight q p)) _ _ hlen
 exact eq_trans_obj (eq_symm_object (unary_congr_obj bit0Code _ _ (eq_trans_obj h1 h2))) hbit

theorem weighted_cap {n:Nat} (q p A:Term n):
 Derives [] (.imp (.eq (mspT A (pos q p)) C0)
    (.le (addT A (weight q p)) (mulT C2 (weight q p)))) := by
 apply Derives.impI
 have h:Derives [.eq (mspT A (pos q p)) C0] (.eq (mspT A (pos q p)) C0):=Derives.hyp (by simp)
 have hc:=weak0 (combined_exact q p) (Γ:=[.eq (mspT A (pos q p)) C0])
 have he:=eq_trans_obj (binary_congr_right .msp A _ _ (Derives.andL hc)) h
 have hcap:=Derives.impE (weak0 (append_cap (combined q p) A)) he
 exact replace_le_right (binary_congr_right .mul C2 _ _ (Derives.andR hc))
   (replace_le_left (binary_congr_right .add A _ _ (Derives.andR hc)) hcap)

def addAssocF {n:Nat} (a b c:Term n):Form n :=
 .eq (addT (addT a b) c) (addT a (addT b c))
def addAssocO : OpenFormula 3 :=
 .eq (addT (addT (.var 1) (.var 2)) (.var 0)) (addT (.var 1) (addT (.var 2) (.var 0)))

theorem addAssoc_base {n:Nat} (a b:Term n):Derives [] (addAssocF a b C0) :=
 eq_trans_obj (add_zero_obj _) (eq_symm_object (binary_congr_right .add a _ _ (add_zero_obj b)))

theorem addAssoc_step {n:Nat} (a b c:Term n) :
 Derives [] (.imp (addAssocF a b c) (addAssocF a b (succT c))) := by
 apply Derives.impI
 let H:=addAssocF a b c
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hl:=eq_trans_obj (weak0 (add_succ_obj (addT a b) c) (Γ:=[H])) (unary_congr_obj .succ _ _ h)
 have hr:=eq_trans_obj (binary_congr_right .add a _ _ (weak0 (add_succ_obj b c) (Γ:=[H]))) (weak0 (add_succ_obj a (addT b c)))
 exact eq_trans_obj hl (eq_symm_object hr)

theorem addAssoc_closed : Derives [] (.all (embedOpen addAssocO)) := by
 have hb:BaseOpen addAssocO:=BaseOpen.eq (baseAdd (baseAdd (BaseTerm.var _) (BaseTerm.var _)) (BaseTerm.var _))
    (baseAdd (BaseTerm.var _) (baseAdd (BaseTerm.var _) (BaseTerm.var _)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addAssocO hb)) ?_) ?_
 · simpa only [pindBase,addAssocO,addAssocF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,substTerm,plug,addT] using addAssoc_base (.var 0:Term 2) (.var 1)
 · apply Derives.allI
   simpa only [addAssocO,addAssocF,embedOpen,sindStep,subst,subst_binary,subst_succT,substTerm,addT] using addAssoc_step (.var 1:Term 3) (.var 2) (.var 0)

theorem addAssoc {n:Nat} (a b c:Term n):Derives [] (addAssocF a b c) := by
 have h:=reopen_first _ addAssoc_closed
 change Derives [] (addAssocF (.var 1:Term 3) (.var 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases c (Fin.cases a (fun _=>b))) h
 simpa only [List.map_nil,addAssocF,subst,subst_binary,substTerm,addT] using hs

def mulDoubleRightF {n:Nat} (a b:Term n):Form n :=
 .eq (mulT a (mulT C2 b)) (mulT C2 (mulT a b))
def mulDoubleRightO : OpenFormula 2 :=
 .eq (mulT (.var 1) (mulT C2 (.var 0))) (mulT C2 (mulT (.var 1) (.var 0)))

theorem mulDoubleRight_base {n:Nat} (a:Term n):Derives [] (mulDoubleRightF a C0) := by
 have h0:=eq_trans_obj (binary_congr_right .mul a _ _ (mul_zero_obj (C2:Term n))) (mul_zero_obj a)
 have h1:=eq_trans_obj (binary_congr_right .mul C2 _ _ (mul_zero_obj a)) (mul_zero_obj _)
 exact eq_trans_obj h0 (eq_symm_object h1)

theorem mulDoubleRight_step {n:Nat} (a b:Term n):
 Derives [] (.imp (mulDoubleRightF a b) (mulDoubleRightF a (succT b))) := by
 apply Derives.impI
 let H:=mulDoubleRightF a b
 have h:Derives [H] H:=Derives.hyp (by simp)
 have h0:=binary_congr_right .mul a _ _ (weak0 (double_succ_obj b) (Γ:=[H]))
 have h1:=eq_trans_obj (weak0 (mul_succ_obj a (succT (mulT C2 b))) (Γ:=[H]))
   (binary_congr_left .add _ _ a (weak0 (mul_succ_obj a (mulT C2 b))))
 have h2:=binary_congr_left .add _ _ a (binary_congr_left .add _ _ a h)
 have h3:=weak0 (addAssoc (mulT C2 (mulT a b)) a a) (Γ:=[H])
 have h4:=binary_congr_right .add (mulT C2 (mulT a b)) _ _ (eq_symm_object (weak0 (doubleSelf a) (Γ:=[H])))
 have h5:=weak0 (doubleAdd (mulT a b) a) (Γ:=[H])
 have h6:=binary_congr_right .mul C2 _ _ (eq_symm_object (weak0 (mul_succ_obj a b) (Γ:=[H])))
 exact eq_trans_obj h0 (eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 (eq_trans_obj h4 (eq_trans_obj h5 h6)))))

theorem mulDoubleRight_closed : Derives [] (.all (embedOpen mulDoubleRightO)) := by
 have h2:BaseTerm (C2:Term 2):=baseSucc (baseSucc (BaseTerm.zero _))
 have hb:BaseOpen mulDoubleRightO:=BaseOpen.eq (baseMul (BaseTerm.var _) (baseMul h2 (BaseTerm.var _)))
     (baseMul h2 (baseMul (BaseTerm.var _) (BaseTerm.var _)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulDoubleRightO hb)) ?_) ?_
 · simpa only [pindBase,mulDoubleRightO,mulDoubleRightF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_c2,substTerm,plug,mulT] using mulDoubleRight_base (.var 0:Term 1)
 · apply Derives.allI
   simpa only [mulDoubleRightO,mulDoubleRightF,embedOpen,sindStep,subst,subst_binary,subst_c2,subst_succT,substTerm,mulT] using mulDoubleRight_step (.var 1:Term 2) (.var 0)

theorem mulDoubleRight {n:Nat} (a b:Term n):Derives [] (mulDoubleRightF a b) := by
 have h:=reopen_first _ mulDoubleRight_closed
 change Derives [] (mulDoubleRightF (.var 1:Term 2) (.var 0)) at h
 have hs:=Derives.sub (Fin.cases b (fun _=>a)) h
 simpa only [List.map_nil,mulDoubleRightF,subst,subst_binary,subst_c2,substTerm,mulT] using hs

theorem nextWeight {n:Nat} (q p cur:Term n):
 Derives [] (.imp (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p))
   (.eq (weight q cur) (mulT C2 (weight q p)))) := by
 apply Derives.impI
 let H:Form n:=.and (.not (.eq cur C0)) (.eq (mspT cur C1) p)
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hs:=Derives.impE (weak0 (smashHalf cur)) (Derives.andL h)
 have he:=binary_congr_left .smash _ _ C1 (Derives.andR h)
 have hh:=eq_trans_obj hs (binary_congr_right .mul C2 _ _ he)
 exact eq_trans_obj (binary_congr_right .mul (smashT q C1) _ _ hh) (weak0 (mulDoubleRight (smashT q C1) (smashT p C1)))

theorem weighted_append_zero {n:Nat} (q p A:Term n):
 Derives [] (.eq (appendWeight q p A false) A) := by
 exact eq_trans_obj (binary_congr_right .add A _ _ (Derives.andL (Derives.andR (numArith_at (weight q p)))))
   (add_zero_obj A)
theorem weighted_append_one {n:Nat} (q p A:Term n):
 Derives [] (.eq (appendWeight q p A true) (addT A (weight q p))) :=
 binary_congr_right .add A _ _ (Derives.andR (Derives.andR (numArith_at (weight q p))))

theorem actual_step_cap {n:Nat} (q p cur A:Term n) (e:Bool):
 Derives [] (.imp (.and (.eq (mspT A (pos q p)) C0)
    (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p)))
   (.le (appendWeight q p A e) (weight q cur))) := by
 apply Derives.impI
 let H:Form n:=.and (.eq (mspT A (pos q p)) C0) (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p))
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hcap:=Derives.impE (weak0 (weighted_cap q p A)) (Derives.andL h)
 have hnew:=Derives.impE (weak0 (nextWeight q p cur)) (Derives.andR h)
 cases e
 · have hw:=weak0 (weighted_append_zero q p A) (Γ:=[H])
   have ha:=Derives.andL (numArith_at (weight q p))
   have hA:Derives [H] (.le A (addT A (weight q p))) :=
     replace_le_left (weak0 (add_zero_obj A)) (Derives.impE (weak0 (addR_source A C0 (weight q p))) (weak0 (zero_le_term _)))
   exact replace_le_right (eq_symm_object hnew) (replace_le_left (eq_symm_object hw) (le_trans _ _ _ hA hcap))
 · exact replace_le_right (eq_symm_object hnew) (replace_le_left (eq_symm_object (weak0 (weighted_append_one q p A))) hcap)

theorem weighted_top_tail {n:Nat} (q p A:Term n):
 Derives [] (.imp (.eq (mspT A (pos q p)) C0)
    (.eq (mspT (addT A (weight q p)) (pos q p)) C1)) := by
 apply Derives.impI
 have h:Derives [.eq (mspT A (pos q p)) C0] (.eq (mspT A (pos q p)) C0):=Derives.hyp (by simp)
 have hc:=weak0 (combined_exact q p) (Γ:=[.eq (mspT A (pos q p)) C0])
 have hlen:=Derives.andL hc
 have he:=eq_trans_obj (binary_congr_right .msp A _ _ hlen) h
 have ht:=Derives.impE (weak0 (append_top_tail (combined q p) A)) he
 have hw:=binary_congr_right .add A _ _ (Derives.andR hc)
 have h1:=binary_congr_left .msp _ _ (lenT (combined q p)) hw
 have h2:=binary_congr_right .msp (addT A (weight q p)) _ _ hlen
 exact eq_trans_obj (eq_symm_object (eq_trans_obj h1 h2)) ht

theorem nextPos {n:Nat} (q p cur:Term n):
 Derives [] (.imp (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p))
   (.eq (pos q cur) (succT (pos q p)))) := by
 apply Derives.impI
 let H:Form n:=.and (.not (.eq cur C0)) (.eq (mspT cur C1) p)
 have h:Derives [H] H:=Derives.hyp (by simp)
 have h0:=Derives.impE (weak0 (len_half_obj cur)) (Derives.andL h)
 have h1:=unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ (Derives.andR h))
 exact eq_trans_obj (binary_congr_right .add (lenT q) _ _ (eq_trans_obj h0 h1)) (weak0 (add_succ_obj (lenT q) (lenT p)))

theorem actual_step_fit {n:Nat} (q p cur A:Term n) (e:Bool):
 Derives [] (.imp (.and (.eq (mspT A (pos q p)) C0)
    (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p)))
   (.eq (mspT (appendWeight q p A e) (pos q cur)) C0)) := by
 apply Derives.impI
 let H:Form n:=.and (.eq (mspT A (pos q p)) C0) (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p))
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hpos:=Derives.impE (weak0 (nextPos q p cur)) (Derives.andR h)
 cases e
 · have he:=weak0 (weighted_append_zero q p A) (Γ:=[H])
   have hz:=Derives.impE (weak0 (zeroPersist_at A (pos q p) (succT (pos q p))))
      (Derives.andI (weak0 (mono_apply _ _ (refl_source _))) (Derives.andL h))
   exact eq_trans_obj (binary_congr_left .msp _ _ _ he) (eq_trans_obj (binary_congr_right .msp A _ _ hpos) hz)
 · have he:=weak0 (weighted_append_one q p A) (Γ:=[H])
   let Z:=addT A (weight q p)
   have htop:=Derives.impE (weak0 (weighted_top_tail q p A)) (Derives.andL h)
   have h1:Derives [H] (.eq (mspT C1 C1) C0):=by
     have h01:Derives [H] (.eq (C1:Term n) (digitT true C0)) :=
       eq_symm_object (unary_congr_obj .succ _ _ (weak0 (mul_zero_obj (C2:Term n))))
     exact digit_half_at true C1 C0 h01
   have hz:=eq_trans_obj (eq_symm_object (weak0 (tail_half Z (pos q p))))
     (eq_trans_obj (binary_congr_left .msp _ _ C1 htop) h1)
   exact eq_trans_obj (binary_congr_left .msp _ _ _ he) (eq_trans_obj (binary_congr_right .msp Z _ _ hpos) hz)

#print axioms weighted_top_tail
#print axioms nextPos
#print axioms actual_step_fit
#print axioms addAssoc
#print axioms mulDoubleRight
#print axioms nextWeight
#print axioms weighted_append_zero
#print axioms weighted_append_one
#print axioms actual_step_cap
#print axioms combined_exact
#print axioms weighted_append
#print axioms weighted_top
#print axioms weighted_cap
#print axioms mulDouble
#print axioms shiftTail
#print axioms shifted_top
#print axioms shiftLen
#print axioms shifted_nonzero
#print axioms shiftedSmash
end
end Z2163
