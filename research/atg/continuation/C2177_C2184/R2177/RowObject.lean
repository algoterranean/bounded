import R2169Actual
namespace R2177
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 R2169
noncomputable section
set_option maxHeartbeats 6000000
abbrev oldEq := ATG.BinaryPVCompare.eqCode
def oldEqT {n:Nat}(a b:Term n):Term n:=binary oldEq a b
theorem oldEq_expand {n:Nat}(a b:Term n):Derives [] (.eq (oldEqT a b) (mulT (oldLeT a b) (oldLeT b a))):=by
  let t:Term 2:=mul (ATG.BinaryPVCompare.leT (.var 0) (.var 1)) (ATG.BinaryPVCompare.leT (.var 1) (.var 0))
  let s:Sub 2 n:=Fin.cases a (fun _=>b)
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have hl {m:Nat}(x y:Term m):ATG.BinaryPVCompare.leT x y=oldLeT x y:=by
    unfold ATG.BinaryPVCompare.leT oldLeT binary
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>have hj:j=0:=Subsingleton.elim j 0;subst j;rfl
  have he:substTerm s t=mulT (oldLeT a b) (oldLeT b a):=by
    unfold t
    rw [←mulT_eq,hl,hl]
    simp only [mulT,oldLeT,subst_binary,substTerm,s]
    rfl
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,oldEqT,oldEq,ATG.BinaryPVCompare.eqCode,t,binary,s] using ht
theorem oldEq_boolean {n:Nat}(a b:Term n):Derives [] (boolForm (oldEqT a b)) :=
  bool_replace _ _ (eq_symm_object (oldEq_expand a b)) (bool_mul_obj _ _ (oldLe_boolean a b) (oldLe_boolean b a))

theorem boolProduct_one {n:Nat}{Γ:List (Form n)}(a b:Term n)
    (ha:Derives Γ (boolForm a))(hb:Derives Γ (boolForm b))(hm:Derives Γ (.eq (mulT a b) C1)):
    Derives Γ (.and (.eq a C1) (.eq b C1)):=by
  have bad(u v:Bool)(hc:(u&&v)=false)
      (hx:Derives (.eq b (cv v)::.eq a (cv u)::Γ) (.eq a (cv u)))
      (hy:Derives (.eq b (cv v)::.eq a (cv u)::Γ) (.eq b (cv v))):
      Derives (.eq b (cv v)::.eq a (cv u)::Γ) .falsum := by
    have h0:=eq_trans_obj (binary_congr_left .mul a _ b hx)
      (eq_trans_obj (binary_congr_right .mul (cv u) b _ hy) (weak0 (ground_mul_bits u v)))
    rw [hc] at h0
    exact zero_one_false (eq_trans_obj (eq_symm_object h0) (wcons _ (wcons _ hm)))
  apply Derives.orE ha
  · apply Derives.orE (wcons _ hb)
    · exact Derives.falseE (bad false false rfl (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))
    · exact Derives.falseE (bad false true rfl (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))
  · apply Derives.orE (wcons _ hb)
    · exact Derives.falseE (bad true false rfl (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))
    · exact Derives.andI (Derives.hyp (by simp)) (Derives.hyp (by simp))
theorem oldEq_correct {n:Nat}(a b:Term n):Derives [] (.and
    (.imp (.eq (oldEqT a b) C1) (.eq a b)) (.imp (.eq a b) (.eq (oldEqT a b) C1))):=by
  apply Derives.andI
  · apply Derives.impI
    have h:Derives [.eq (oldEqT a b) C1] (.eq (oldEqT a b) C1):=Derives.hyp (by simp)
    have hm:=eq_trans_obj (eq_symm_object (weak0 (oldEq_expand a b))) h
    have hh:=boolProduct_one _ _ (weak0 (oldLe_boolean a b)) (weak0 (oldLe_boolean b a)) hm
    exact Derives.impE (weak0 (anti_source a b)) (Derives.andI
      (Derives.impE (Derives.andL (weak0 (oldLe_correct a b))) (Derives.andL hh))
      (Derives.impE (Derives.andL (weak0 (oldLe_correct b a))) (Derives.andR hh)))
  · apply Derives.impI
    have h:Derives [.eq a b] (.eq a b):=Derives.hyp (by simp)
    have h1:=replace_le_right h (weak0 (refl_source a))
    have h2:=replace_le_left h (weak0 (refl_source a))
    exact eq_trans_obj (weak0 (oldEq_expand a b)) (mul_one_intro _ _
      (Derives.impE (Derives.andR (weak0 (oldLe_correct a b))) h1)
      (Derives.impE (Derives.andR (weak0 (oldLe_correct b a))) h2))
theorem oldEq_zero {n:Nat}(a b:Term n):Derives [] (.and
    (.imp (.eq (oldEqT a b) C0) (.not (.eq a b)))
    (.imp (.not (.eq a b)) (.eq (oldEqT a b) C0))):=by
  apply Derives.andI
  · apply Derives.impI;apply Derives.notI
    have h0:Derives [.eq a b,.eq (oldEqT a b) C0] (.eq (oldEqT a b) C0):=Derives.hyp (by simp)
    have he:Derives [.eq a b,.eq (oldEqT a b) C0] (.eq a b):=Derives.hyp (by simp)
    have h1:=Derives.impE (Derives.andR (weak0 (oldEq_correct a b))) he
    exact zero_one_false (eq_trans_obj (eq_symm_object h0) h1)
  · apply Derives.impI
    have hn:Derives [.not (.eq a b)] (.not (.eq a b)):=Derives.hyp (by simp)
    apply Derives.orE (weak0 (oldEq_boolean a b))
    · exact Derives.hyp (by simp)
    · exact Derives.falseE (Derives.notE (wcons _ hn)
        (Derives.impE (Derives.andL (weak0 (oldEq_correct a b))) (Derives.hyp (by simp))))
-- The exact historical R2153 definition, unchanged.
def rowBitCode : Code 4 := .compose
  (.app oldEq ![.app D2034.paidCode ![.var 0,.var 1,.var 2],.var 3])
def rowBitT {n:Nat}(c b T j:Term n):Term n:=quaternary rowBitCode c b T j
theorem rowBit_expand {n:Nat}(c b T j:Term n):Derives [] (.eq (rowBitT c b T j) (oldEqT (paidT c b T) j)):=by
  let t:Term 4:=.app oldEq ![.app D2034.paidCode ![.var 0,.var 1,.var 2],.var 3]
  let s:Sub 4 n:=Fin.cases c (Fin.cases b (Fin.cases T (fun _=>j)))
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=oldEqT (paidT c b T) j:=by
    unfold t oldEqT
    change Term.app oldEq _ = Term.app oldEq _
    congr; funext i; cases i using Fin.cases with
    | zero=>
      change substTerm s (.app D2034.paidCode ![.var 0,.var 1,.var 2])=paidT c b T
      change Term.app D2034.paidCode _=Term.app D2034.paidCode _
      congr; funext k; cases k using Fin.cases with
      | zero=>rfl
      | succ k=>cases k using Fin.cases with
        | zero=>rfl
        | succ k=>have hk:k=0:=Subsingleton.elim k 0;subst k;rfl
    | succ i=>have hi:i=0:=Subsingleton.elim i 0;subst i;rfl
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,rowBitT,rowBitCode,t,quaternary,s] using ht
theorem rowBit_boolean {n:Nat}(c b T j:Term n):Derives [] (boolForm (rowBitT c b T j)) :=
  bool_replace _ _ (eq_symm_object (rowBit_expand c b T j)) (oldEq_boolean (paidT c b T) j)
theorem rowBit_correct {n:Nat}(c b T j:Term n):Derives [] (.and
    (.imp (.eq (rowBitT c b T j) C1) (.eq (paidT c b T) j))
    (.imp (.eq (paidT c b T) j) (.eq (rowBitT c b T j) C1))):=by
  apply Derives.andI
  · apply Derives.impI
    exact Derives.impE (Derives.andL (weak0 (oldEq_correct (paidT c b T) j)))
      (eq_trans_obj (eq_symm_object (weak0 (rowBit_expand c b T j))) (Derives.hyp (by simp)))
  · apply Derives.impI
    exact eq_trans_obj (weak0 (rowBit_expand c b T j))
      (Derives.impE (Derives.andR (weak0 (oldEq_correct (paidT c b T) j))) (Derives.hyp (by simp)))
theorem rowBit_zero {n:Nat}(c b T j:Term n):Derives [] (.and
    (.imp (.eq (rowBitT c b T j) C0) (.not (.eq (paidT c b T) j)))
    (.imp (.not (.eq (paidT c b T) j)) (.eq (rowBitT c b T j) C0))):=by
  apply Derives.andI
  · apply Derives.impI
    exact Derives.impE (Derives.andL (weak0 (oldEq_zero (paidT c b T) j)))
      (eq_trans_obj (eq_symm_object (weak0 (rowBit_expand c b T j))) (Derives.hyp (by simp)))
  · apply Derives.impI
    exact eq_trans_obj (weak0 (rowBit_expand c b T j))
      (Derives.impE (Derives.andR (weak0 (oldEq_zero (paidT c b T) j))) (Derives.hyp (by simp)))
theorem rowBit_unique {n:Nat}(c b T j k:Term n):Derives [] (.imp
    (.and (.eq (rowBitT c b T j) C1) (.eq (rowBitT c b T k) C1)) (.eq j k)):=by
  apply Derives.impI
  let H:Form n:=.and (.eq (rowBitT c b T j) C1) (.eq (rowBitT c b T k) C1)
  have h:Derives [H] H:=Derives.hyp (by simp)
  exact eq_trans_obj (eq_symm_object (Derives.impE (Derives.andL (weak0 (rowBit_correct c b T j))) (Derives.andL h)))
    (Derives.impE (Derives.andL (weak0 (rowBit_correct c b T k))) (Derives.andR h))
theorem rowBit_exists_paid {n:Nat}(c b T y:Term n):
  Derives [] (.imp (.eq (lenT y) (succT T))
    (.and (.le (succT (paidT c b T)) (lenT y))
          (.eq (rowBitT c b T (paidT c b T)) C1))) :=by
  apply Derives.impI
  have h:Derives [.eq (lenT y) (succT T)] (.eq (lenT y) (succT T)):=Derives.hyp (by simp)
  exact Derives.andI
    (replace_le_right (eq_symm_object h) (Derives.impE (Derives.andR (weak0 (shift_source (paidT c b T) T))) (weak0 (paid_bound c b T))))
    (Derives.impE (Derives.andR (weak0 (rowBit_correct c b T (paidT c b T)))) (Derives.eqRefl _))
theorem archived_rowBit_correct:
  Archived.PrintedProvable (Archived.closeAll (.and
    (.imp (.eq (rowBitT (.var 0:Term 4) (.var 1) (.var 2) (.var 3)) C1)
      (.eq (paidT (.var 0) (.var 1) (.var 2)) (.var 3)))
    (.imp (.eq (paidT (.var 0) (.var 1) (.var 2)) (.var 3))
      (.eq (rowBitT (.var 0) (.var 1) (.var 2) (.var 3)) C1)))) :=
  exact_archived_transfer _ (rowBit_correct _ _ _ _)
-- Exact R2145 marked-append syntax, without replacing it by an unmarked builder.
def appendCode : Code 2 := .compose
  (addT (.var 0) (mulT (succT (.var 1)) (mspT (binary .smash (.var 0) C1) C1)))
def appendT {n:Nat}(z e:Term n):Term n:=binary appendCode z e
def weightZ {n:Nat}(z:Term n):Term n:=smashT (mspT z C1) C1
def indexZ {n:Nat}(z:Term n):Term n:=lenT (mspT z C1)
theorem append_expand {n:Nat}(z e:Term n):Derives [] (.eq (appendT z e)
    (addT z (mulT (succT e) (mspT (smashT z C1) C1)))):=by
  let t:Term 2:=addT (.var 0) (mulT (succT (.var 1)) (mspT (binary .smash (.var 0) C1) C1))
  let s:Sub 2 n:=Fin.cases z (fun _=>e)
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=addT z (mulT (succT e) (mspT (smashT z C1) C1)):=by
    unfold t addT mulT mspT smashT
    simp only [subst_binary,subst_succT,subst_const_one,substTerm,s]
    rfl
  have hf:Derives [] (.eq (appendT z e) (substTerm s t)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,appendT,appendCode,t,binary,s] using ht
  rw [he] at hf; exact hf
theorem marker_weight {n:Nat}{Γ:List (Form n)}(z:Term n)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (mspT (smashT z C1) C1) (weightZ z)) :=
  digit_half_at false _ _ (Derives.impE (weak0 (Z2163.smashHalf z)) hn)

theorem marker_index {n:Nat}{Γ:List (Form n)}(z:Term n)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (lenT z) (succT (indexZ z))) := Derives.impE (weak0 (len_half_obj z)) hn

-- A nonempty marked number has actual high tail one. No assumed encoding oracle.
theorem marker_top {n:Nat}{Γ:List (Form n)}(z:Term n)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (mspT z (indexZ z)) C1):=by
  let j:=indexZ z
  have hl:=marker_index z hn
  have hz:=eq_trans_obj (binary_congr_right .msp z _ _ (eq_symm_object hl)) (weak0 (self_saturation_source z))
  have hp:Derives Γ (.or (.eq (mspT z j) (digitT false (mspT z (succT j))))
      (.eq (mspT z j) (digitT true (mspT z (succT j))))) := weak0 (msp_parity_obj z j)
  apply Derives.orE hp
  · have h:Derives (.eq (mspT z j) (digitT false (mspT z (succT j)))::Γ)
      (.eq (mspT z j) (digitT false (mspT z (succT j)))):=Derives.hyp (by simp)
    have h0:=eq_trans_obj h (eq_trans_obj (binary_congr_right .mul C2 _ _ (wcons _ hz)) (weak0 (mul_zero_obj C2)))
    have hlen:=Z2163.zero_tail_len_bound z j h0
    exact Derives.falseE (Derives.notE (succ_not_le_self j) (replace_le_left (wcons _ hl) hlen))
  · have h:Derives (.eq (mspT z j) (digitT true (mspT z (succT j)))::Γ)
      (.eq (mspT z j) (digitT true (mspT z (succT j)))):=Derives.hyp (by simp)
    exact eq_trans_obj h (unary_congr_obj .succ _ _ (eq_trans_obj
      (binary_congr_right .mul C2 _ _ (wcons _ hz)) (weak0 (mul_zero_obj C2))))

theorem tail_one_len {n:Nat}{Γ:List (Form n)}(z j:Term n)(ht:Derives Γ (.eq (mspT z j) C1)):
    Derives Γ (.eq (lenT z) (succT j)):=by
  have hj : Derives Γ (.le j (lenT z)):=by
    apply Derives.orE (weak0 (total_source j (lenT z)))
    · exact Derives.hyp (by simp)
    · have h:Derives (.le (lenT z) j::Γ) (.le (lenT z) j):=Derives.hyp (by simp)
      have hz:=Derives.impE (weak0 (zeroPersist_at z (lenT z) j))
        (Derives.andI h (weak0 (self_saturation_source z)))
      exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hz) (wcons _ ht)))
  have hh:=Derives.impE (weak0 (Z2163.tailLen z j)) hj
  have he:=eq_trans_obj (unary_congr_obj .len _ _ ht) (weak0 (R2169.lenOne (m:=n)))
  exact eq_trans_obj hh (eq_trans_obj (binary_congr_right .add j _ _ he)
    (eq_trans_obj (weak0 (add_succ_obj j C0)) (unary_congr_obj .succ _ _ (weak0 (add_zero_obj j)))))

theorem append_false_expr {n:Nat}{Γ:List (Form n)}(z:Term n)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (appendT z C0) (addT z (weightZ z))) := by
  have he:=binary_congr_right .mul C1 _ _ (marker_weight z hn)
  exact eq_trans_obj (weak0 (append_expand z C0))
    (binary_congr_right .add z _ _ (eq_trans_obj he (weak0 (Derives.andR (Derives.andR (numArith_at (weightZ z)))))))
theorem append_true_expr {n:Nat}{Γ:List (Form n)}(z:Term n)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (appendT z C1) (addT (addT z (weightZ z)) (weightZ z))) := by
  have he:=binary_congr_right .mul C2 _ _ (marker_weight z hn)
  have hh:=eq_trans_obj he (weak0 (Z2163.doubleSelf (weightZ z)))
  exact eq_trans_obj (weak0 (append_expand z C1))
    (eq_trans_obj (binary_congr_right .add z _ _ hh) (eq_symm_object (weak0 (Z2163.addAssoc z (weightZ z) (weightZ z)))))

theorem add_marker_tail {n:Nat}{Γ:List (Form n)}(z A:Term n):
    Derives Γ (.eq (mspT (addT A (weightZ z)) (indexZ z)) (addT (mspT A (indexZ z)) C1)):=by
  have h:=Derives.impE (weak0 (Z2163.addTail (mspT z C1) A (indexZ z)) (Γ:=Γ)) (weak0 (refl_source _))
  exact eq_trans_obj h (binary_congr_right .add (mspT A (indexZ z)) _ _ (weak0 (Z2163.smash_top_tail (mspT z C1))))
theorem addOneOne {n:Nat}:Derives [] (.eq (addT (C1:Term n) C1) C2):=by
  exact eq_trans_obj (add_succ_obj C1 C0) (unary_congr_obj .succ _ _ (add_zero_obj C1))
theorem addTwoOne {n:Nat}:Derives [] (.eq (addT (C2:Term n) C1) C3):=by
  exact eq_trans_obj (add_succ_obj C2 C0) (unary_congr_obj .succ _ _ (add_zero_obj C2))
theorem append_tail {n:Nat}{Γ:List (Form n)}(z:Term n)(e:Bool)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (mspT (appendT z (cv e)) (indexZ z)) (if e then C3 else C2)):=by
  have ht:=eq_trans_obj (add_marker_tail z z) (eq_trans_obj (binary_congr_left .add _ _ C1 (marker_top z hn)) (weak0 addOneOne))
  cases e
  · exact eq_trans_obj (binary_congr_left .msp _ _ (indexZ z) (append_false_expr z hn)) ht
  · exact eq_trans_obj (binary_congr_left .msp _ _ (indexZ z) (append_true_expr z hn))
      (eq_trans_obj (add_marker_tail z (addT z (weightZ z))) (eq_trans_obj
        (binary_congr_left .add _ _ C1 ht) (weak0 addTwoOne)))
theorem append_digit {n:Nat}{Γ:List (Form n)}(z:Term n)(e:Bool)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (mspT (appendT z (cv e)) (indexZ z)) (digitT e C1)):=by
  have he:Derives [] (.eq (mulT (C2:Term n) C1) C2):=Z2163.mulOneRight C2
  cases e
  · exact eq_trans_obj (append_tail z false hn) (eq_symm_object (weak0 he))
  · exact eq_trans_obj (append_tail z true hn) (eq_symm_object (unary_congr_obj .succ _ _ (weak0 he)))

theorem append_new_bit {n:Nat}{Γ:List (Form n)}(z:Term n)(e:Bool)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (bitT (appendT z (cv e)) (indexZ z)) (cv e)) :=
  bit_digit_source e _ _ C1 (append_digit z e hn)
theorem append_new_marker {n:Nat}{Γ:List (Form n)}(z:Term n)(e:Bool)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (mspT (appendT z (cv e)) (succT (indexZ z))) C1) :=by
  have hh:=digit_half_at e _ C1 (append_digit z e hn)
  exact eq_trans_obj (eq_symm_object (weak0 (Z2163.tail_half (appendT z (cv e)) (indexZ z)))) hh
theorem append_length {n:Nat}{Γ:List (Form n)}(z:Term n)(e:Bool)(hn:Derives Γ (.not (.eq z C0))):
    Derives Γ (.eq (lenT (appendT z (cv e))) (succT (lenT z))) :=
  eq_trans_obj (tail_one_len _ _ (append_new_marker z e hn))
    (unary_congr_obj .succ _ _ (eq_symm_object (marker_index z hn)))
theorem append_earlier_bit {n:Nat}{Γ:List (Form n)}(z i:Term n)(e:Bool)(hn:Derives Γ (.not (.eq z C0)))
    (hi:Derives Γ (strictF i (indexZ z))):
    Derives Γ (.eq (bitT (appendT z (cv e)) i) (bitT z i)):=by
  have ha(A:Term n):Derives Γ (.eq (bitT (addT A (weightZ z)) i) (bitT A i)):=
    Derives.impE (weak0 (Z2163.append_old_bit (mspT z C1) A i)) hi
  cases e
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i (append_false_expr z hn))) (ha z)
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i (append_true_expr z hn)))
      (eq_trans_obj (ha (addT z (weightZ z))) (ha z))
-- R2161 exact inner row step and row loop syntax.
def rowStep : Code 7 := .compose
  (.app appendCode ![.var 0,.app rowBitCode ![.var 2,.var 3,.var 4,len (.var 1)]])
def rowLoop : Code 6 := .notation (.compose (.var 3)) rowStep rowStep (.compose (.var 5))
def args6 {n:Nat}(y p b T a C:Term n):Fin 6→Term n :=
  Fin.cases y (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C)))))
def args7 {n:Nat}(z y p b T a C:Term n):Fin 7→Term n :=Fin.cases z (args6 y p b T a C)
def rowStepT {n:Nat}(z y p b T a C:Term n):Term n:=.app rowStep (args7 z y p b T a C)
def rowLoopT {n:Nat}(y p b T a C:Term n):Term n:=.app rowLoop (args6 y p b T a C)
theorem subst_args6 {n m:Nat}(s:Sub n m)(y p b T a C:Term n):
    (fun j=>substTerm s (args6 y p b T a C j))=args6 (substTerm s y) (substTerm s p)
      (substTerm s b) (substTerm s T) (substTerm s a) (substTerm s C):=by
  funext j
  have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
  rcases hj with h|h|h|h|h|h <;> subst j <;>rfl
theorem subst_args7 {n m:Nat}(s:Sub n m)(z y p b T a C:Term n):
    (fun j=>substTerm s (args7 z y p b T a C j))=args7 (substTerm s z) (substTerm s y) (substTerm s p)
      (substTerm s b) (substTerm s T) (substTerm s a) (substTerm s C):=by
  funext j
  have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
  rcases hj with h|h|h|h|h|h|h <;> subst j <;>rfl

theorem rowStep_expand {n:Nat}(z y p b T a C:Term n):Derives [] (.eq (rowStepT z y p b T a C)
    (appendT z (rowBitT p b T (lenT y)))):=by
  let t:Term 7:=.app appendCode ![.var 0,.app rowBitCode ![.var 2,.var 3,.var 4,len (.var 1)]]
  let s:Sub 7 n:=args7 z y p b T a C
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=appendT z (rowBitT p b T (lenT y)):=by
    unfold t appendT
    change Term.app appendCode _=Term.app appendCode _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      have hj:j=0:=Subsingleton.elim j 0;subst j
      change substTerm s (.app rowBitCode ![.var 2,.var 3,.var 4,len (.var 1)])=rowBitT p b T (lenT y)
      change Term.app rowBitCode _=Term.app rowBitCode _
      congr;funext k
      have hk:k=0∨k=1∨k=2∨k=3:=by omega
      rcases hk with h|h|h|h <;> subst k <;>rfl
  have hterm:Derives [] (.eq (rowStepT z y p b T a C) (substTerm s t)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,rowStepT,rowStep,t,s] using ht
  rw [he] at hterm;exact hterm

theorem append_bit_congr {n:Nat}{Γ:List (Form n)}(z e e':Term n)(h:Derives Γ (.eq e e')):
    Derives Γ (.eq (appendT z e) (appendT z e')) :=
  binary_congr_right appendCode z e e' h
theorem rowStep_local {n:Nat}{Γ:List (Form n)}(z y p b T a C:Term n)
    (hz:Derives Γ (.not (.eq z C0))):
    Derives Γ (.and (.eq (lenT (rowStepT z y p b T a C)) (succT (lenT z)))
      (.and (.eq (bitT (rowStepT z y p b T a C) (indexZ z)) (rowBitT p b T (lenT y)))
            (.eq (mspT (rowStepT z y p b T a C) (lenT z)) C1))) :=by
  let v:=rowBitT p b T (lenT y)
  let next:=rowStepT z y p b T a C
  have helper(e:Bool)(he:Derives (.eq v (cv e)::Γ) (.eq v (cv e))):
      Derives (.eq v (cv e)::Γ) (.and (.eq (lenT next) (succT (lenT z)))
        (.and (.eq (bitT next (indexZ z)) v) (.eq (mspT next (lenT z)) C1))) :=by
    have hx:=eq_trans_obj (weak0 (rowStep_expand z y p b T a C)) (append_bit_congr z v _ he)
    have hlen:=eq_trans_obj (unary_congr_obj .len _ _ hx) (append_length z e (wcons _ hz))
    have hbit:=eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (indexZ z) hx))
      (eq_trans_obj (append_new_bit z e (wcons _ hz)) (eq_symm_object he))
    have hm:=eq_trans_obj (binary_congr_left .msp _ _ (lenT z) hx)
      (eq_trans_obj (binary_congr_right .msp _ _ _ (marker_index z (wcons _ hz))) (append_new_marker z e (wcons _ hz)))
    exact Derives.andI hlen (Derives.andI hbit hm)
  apply Derives.orE (weak0 (rowBit_boolean p b T (lenT y)))
  · exact helper false (Derives.hyp (by simp [cv]))
  · exact helper true (Derives.hyp (by simp [cv]))
theorem rowStep_old {n:Nat}{Γ:List (Form n)}(z y p b T a C i:Term n)
    (hz:Derives Γ (.not (.eq z C0)))(hi:Derives Γ (strictF i (indexZ z))):
    Derives Γ (.eq (bitT (rowStepT z y p b T a C) i) (bitT z i)):=by
  let v:=rowBitT p b T (lenT y)
  have helper(e:Bool)(he:Derives (.eq v (cv e)::Γ) (.eq v (cv e))):
      Derives (.eq v (cv e)::Γ) (.eq (bitT (rowStepT z y p b T a C) i) (bitT z i)):=by
    have hx:=eq_trans_obj (weak0 (rowStep_expand z y p b T a C)) (append_bit_congr z v _ he)
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i hx))
      (append_earlier_bit z i e (wcons _ hz) (wcons _ hi))
  apply Derives.orE (weak0 (rowBit_boolean p b T (lenT y)))
  · exact helper false (Derives.hyp (by simp [cv]))
  · exact helper true (Derives.hyp (by simp [cv]))

-- A paid length inequality gives a genuine numerical cap guard, not a standard evaluator premise.
theorem length_strict_numeric {n:Nat}{Γ:List (Form n)}(A C:Term n)
    (h:Derives Γ (.le (succT (lenT A)) (lenT C))):
    Derives Γ (.le A C):=by
  apply Derives.orE (weak0 (total_source A C))
  · exact Derives.hyp (by simp)
  · have he:Derives (.le C A::Γ) (.le C A):=Derives.hyp (by simp)
    have hz:=saturation_dominance C A he
    have hl:=Z2163.zero_tail_len_bound C (lenT A) hz
    exact Derives.falseE (Derives.notE (succ_not_le_self (lenT A))
      (le_trans _ _ _ (wcons _ h) hl))
def rowBoundT {n:Nat}(y p b T a C:Term n):Term n:=.app (.compose (.var 5)) (args6 y p b T a C)
theorem rowBound_eq {n:Nat}(y p b T a C:Term n):Derives [] (.eq (rowBoundT y p b T a C) C):=by
  let s:Sub 6 n:=args6 y p b T a C
  have h:=Derives.sub s (Derives.ax (Ax.term (.var 5:Term 6)):Derives [] (embedOpen (termAxiom (.var 5:Term 6))))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,rowBoundT,s,args6] using h
theorem rowBase_eq {n:Nat}(p b T a C:Term n):
    Derives [] (.eq (.app (.compose (.var 3:Term 5)) (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C)))))) a):=by
  let s:Sub 5 n:=Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C))))
  have h:=Derives.sub s (Derives.ax (Ax.term (.var 3:Term 5)):Derives [] (embedOpen (termAxiom (.var 3:Term 5))))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,s] using h

theorem rowLoop_zero {n:Nat}{Γ:List (Form n)}(p b T a C:Term n)(h:Derives Γ (.le a C)):
    Derives Γ (.eq (rowLoopT C0 p b T a C) a):=by
  let g:Code 5:=.compose (.var 3)
  let bd:Code 6:=.compose (.var 5)
  have h0:Derives [] (embedOpen (.imp (.le (appBase g) (appY bd z))
      (.eq (appY rowLoop z) (appBase g)))):=by
    apply Derives.ax
    exact Ax.notation g rowStep rowStep bd _ (by simp [notationAxioms,rowLoop,g,bd,yVar])
  let s:Sub 6 n:=args6 C0 p b T a C
  have hh:=Derives.sub s h0
  have hA:substTerm s (appBase g)=.app g (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C))))) := rfl
  have hY(f:Code 6):substTerm s (appY f z)=.app f (args6 C0 p b T a C):=by
    unfold appY
    change Term.app f _=Term.app f _
    congr;funext j
    cases j using Fin.cases with
    | zero=>change substTerm s z=C0;exact subst_zero_hist s
    | succ j=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        cases j using Fin.cases with
        | zero=>rfl
        | succ j=>
          cases j using Fin.cases with
          | zero=>rfl
          | succ j=>
            cases j using Fin.cases with
            | zero=>rfl
            | succ j=>
              cases j using Fin.cases with
              | zero=>rfl
              | succ j=>exact Fin.elim0 j
  have hr:Derives [] (.imp (.le (.app g (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C)))))) (rowBoundT C0 p b T a C))
      (.eq (rowLoopT C0 p b T a C) (.app g (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C)))))))) := by
    simpa only [List.map_nil,embedOpen,subst,hA,hY,rowLoopT,rowBoundT,bd] using hh
  have hg:=rowBase_eq p b T a C
  have hc:=rowBound_eq C0 p b T a C
  exact eq_trans_obj (Derives.impE (weak0 hr) (replace_le_right (eq_symm_object (weak0 hc))
    (replace_le_left (eq_symm_object (weak0 hg)) h))) (weak0 hg)

-- Exact local recurrence with original guard preserved.
theorem rowLoopY {n:Nat}(s:Sub 6 n)(y p b T a C:Term n)(h:s=args6 y p b T a C)
    (f:Code 6)(t:Term 6):
    substTerm s (appY f t)=.app f (args6 (substTerm s t) p b T a C):=by
  subst s
  unfold appY
  change Term.app f _=Term.app f _
  congr;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        cases j using Fin.cases with
        | zero=>rfl
        | succ j=>
          cases j using Fin.cases with
          | zero=>rfl
          | succ j=>
            cases j using Fin.cases with
            | zero=>rfl
            | succ j=>exact Fin.elim0 j
theorem rowLoopStepSub {n:Nat}(s:Sub 6 n)(y p b T a C:Term n)(h:s=args6 y p b T a C)
    (t u:Term 6):
    substTerm s (appStep rowStep t u)=rowStepT (substTerm s t) (substTerm s u) p b T a C:=by
  subst s
  unfold appStep rowStepT
  change Term.app rowStep _=Term.app rowStep _
  congr;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        cases j using Fin.cases with
        | zero=>rfl
        | succ j=>
          cases j using Fin.cases with
          | zero=>rfl
          | succ j=>
            cases j using Fin.cases with
            | zero=>rfl
            | succ j=>
              cases j using Fin.cases with
              | zero=>rfl
              | succ j=>exact Fin.elim0 j
theorem rowLoop_digit {n:Nat}{Γ:List (Form n)}(y p b T a C:Term n)(e:Bool)
    (hn:if e then True else Derives Γ (.not (.eq y C0)))
    (hcap:Derives Γ (.le (rowStepT (rowLoopT y p b T a C) y p b T a C) C)):
    Derives Γ (.eq (rowLoopT (digitT e y) p b T a C) (rowStepT (rowLoopT y p b T a C) y p b T a C)):=by
  let g:Code 5:=.compose (.var 3)
  let bd:Code 6:=.compose (.var 5)
  let s:Sub 6 n:=args6 y p b T a C
  have hy:s 0=y:=rfl
  have hsuc(t:Term 6):substTerm s (succ t)=succT (substTerm s t):=rfl
  have hb:=rowBound_eq (digitT e y) p b T a C
  have hcap':Derives Γ (.le (rowStepT (rowLoopT y p b T a C) y p b T a C) (rowBoundT (digitT e y) p b T a C)) :=
    replace_le_right (eq_symm_object (weak0 hb)) hcap
  cases e
  · have h0:Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z))
        (.le (appStep rowStep (appY rowLoop (.var 0)) (.var 0)) (appY bd (mul two (.var 0)))))
        (.eq (appY rowLoop (mul two (.var 0))) (appStep rowStep (appY rowLoop (.var 0)) (.var 0))))) :=by
      apply Derives.ax
      exact Ax.notation g rowStep rowStep bd _ (by simp [notationAxioms,rowLoop,g,bd,yVar])
    have hh:=Derives.sub s h0
    have hr:Derives [] (.imp (.and (.not (.eq y C0))
        (.le (rowStepT (rowLoopT y p b T a C) y p b T a C) (rowBoundT (digitT false y) p b T a C)))
        (.eq (rowLoopT (digitT false y) p b T a C) (rowStepT (rowLoopT y p b T a C) y p b T a C))) :=by
      simpa only [List.map_nil,embedOpen,subst,rowLoopY s y p b T a C rfl,rowLoopStepSub s y p b T a C rfl,
        subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,hy,rowLoopT,rowBoundT,digitT,mulT_eq,bd] using hh
    exact Derives.impE (weak0 hr) (Derives.andI hn hcap')
  · have h0:Derives [] (embedOpen (.imp
        (.le (appStep rowStep (appY rowLoop (.var 0)) (.var 0)) (appY bd (succ (mul two (.var 0)))))
        (.eq (appY rowLoop (succ (mul two (.var 0)))) (appStep rowStep (appY rowLoop (.var 0)) (.var 0))))) :=by
      apply Derives.ax
      exact Ax.notation g rowStep rowStep bd _ (by simp [notationAxioms,rowLoop,g,bd,yVar])
    have hh:=Derives.sub s h0
    have hr:Derives [] (.imp
        (.le (rowStepT (rowLoopT y p b T a C) y p b T a C) (rowBoundT (digitT true y) p b T a C))
        (.eq (rowLoopT (digitT true y) p b T a C) (rowStepT (rowLoopT y p b T a C) y p b T a C))) :=by
      simpa only [List.map_nil,embedOpen,subst,rowLoopY s y p b T a C rfl,rowLoopStepSub s y p b T a C rfl,
        subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,hy,rowLoopT,rowBoundT,digitT,mulT_eq,bd] using hh
    exact Derives.impE (weak0 hr) hcap'
theorem rowLoop_congr {n:Nat}{Γ:List (Form n)}(y y' p b T a C:Term n)(h:Derives Γ (.eq y y')):
    Derives Γ (.eq (rowLoopT y p b T a C) (rowLoopT y' p b T a C)):=by
  let P:Form (n+1):=.eq (weaken (rowLoopT y p b T a C))
    (rowLoopT (.var 0) (weaken p) (weaken b) (weaken T) (weaken a) (weaken C))
  have hp(t:Term n):instanceOf P t=.eq (rowLoopT y p b T a C) (rowLoopT t p b T a C):=by
    unfold P instanceOf subst
    rw [subst_weaken_term]
    change Form.eq (rowLoopT y p b T a C) (.app rowLoop (fun j=>substTerm (plug t)
      (args6 (.var 0) (weaken p) (weaken b) (weaken T) (weaken a) (weaken C) j)))=_
    rw [subst_args6]
    simp only [subst_weaken_term,substTerm,plug,rowLoopT];rfl
  rw [←hp y']
  apply Derives.eqReplace P y y' h
  rw [hp y];exact Derives.eqRefl _
theorem rowLoop_half {n:Nat}{Γ:List (Form n)}(y p b T a C:Term n)(hn:Derives Γ (.not (.eq y C0)))
    (hc:Derives Γ (.le (rowStepT (rowLoopT (mspT y C1) p b T a C) (mspT y C1) p b T a C) C)):
    Derives Γ (.eq (rowLoopT y p b T a C) (rowStepT (rowLoopT (mspT y C1) p b T a C) (mspT y C1) p b T a C)):=by
  let v:=mspT y C1
  have hp:Derives Γ (.or (.eq y (digitT false v)) (.eq y (digitT true v))) :=weak0 (parity_obj y)
  apply Derives.orE hp
  · have he:Derives (.eq y (digitT false v)::Γ) (.eq y (digitT false v)):=Derives.hyp (by simp)
    have hv:Derives (.eq y (digitT false v)::Γ) (.not (.eq v C0)):=by
      apply Derives.notI
      have hz:Derives (.eq v C0::.eq y (digitT false v)::Γ) (.eq v C0):=Derives.hyp (by simp)
      have ht:=eq_trans_obj (wcons _ he) (eq_trans_obj (binary_congr_right .mul C2 _ _ hz) (weak0 (mul_zero_obj C2)))
      exact Derives.notE (wcons _ (wcons _ hn)) ht
    exact eq_trans_obj (rowLoop_congr y _ p b T a C he) (rowLoop_digit v p b T a C false hv (wcons _ hc))
  · have he:Derives (.eq y (digitT true v)::Γ) (.eq y (digitT true v)):=Derives.hyp (by simp)
    exact eq_trans_obj (rowLoop_congr y _ p b T a C he) (rowLoop_digit v p b T a C true trivial (wcons _ hc))
def rowFit {n:Nat}(y a C:Term n):Form n :=
  .and (.not (.eq a C0)) (.le (succT (addT (lenT a) (lenT y))) (lenT C))
def rowLenGoal {n:Nat}(y p b T a C:Term n):Form n :=
  .and (.not (.eq (rowLoopT y p b T a C) C0))
       (.eq (lenT (rowLoopT y p b T a C)) (addT (lenT a) (lenT y)))
def rowLenF {n:Nat}(y p b T a C:Term n):Form n:=.imp (rowFit y a C) (rowLenGoal y p b T a C)
theorem nonzero_transport {n:Nat}{Γ:List (Form n)}(x y:Term n)
    (he:Derives Γ (.eq x y))(hy:Derives Γ (.not (.eq y C0))):Derives Γ (.not (.eq x C0)):=by
  apply Derives.notI
  have h:Derives (.eq x C0::Γ) (.eq x C0):=Derives.hyp (by simp)
  exact Derives.notE (wcons _ hy) (eq_trans_obj (eq_symm_object (wcons _ he)) h)

theorem rowLen_base {n:Nat}(p b T a C:Term n):Derives [] (rowLenF C0 p b T a C):=by
  apply Derives.impI
  let H:=rowFit C0 a C
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hl:=eq_trans_obj (binary_congr_right .add (lenT a) _ _ (len_zero_obj)) (add_zero_obj (lenT a))
  have hc:=length_strict_numeric a C (replace_le_left
    (unary_congr_obj .succ _ _ (weak0 hl)) (Derives.andR h))
  have he:=rowLoop_zero p b T a C hc
  exact Derives.andI (nonzero_transport _ _ he (Derives.andL h))
    (eq_trans_obj (unary_congr_obj .len _ _ he) (eq_symm_object (weak0 hl)))

theorem rowFit_transport {n:Nat}{Γ:List (Form n)}(y y' a C:Term n)(he:Derives Γ (.eq y y'))
    (h:Derives Γ (rowFit y a C)):Derives Γ (rowFit y' a C):=
  Derives.andI (Derives.andL h) (replace_le_left (unary_congr_obj .succ _ _
    (binary_congr_right .add (lenT a) _ _ (unary_congr_obj .len _ _ he))) (Derives.andR h))
theorem rowLenGoal_transport {n:Nat}{Γ:List (Form n)}(y y' p b T a C:Term n)(he:Derives Γ (.eq y y'))
    (h:Derives Γ (rowLenGoal y p b T a C)):Derives Γ (rowLenGoal y' p b T a C):=by
  have hr:=rowLoop_congr y y' p b T a C he
  exact Derives.andI (nonzero_transport _ _ (eq_symm_object hr) (Derives.andL h))
    (eq_trans_obj (eq_symm_object (unary_congr_obj .len _ _ hr)) (eq_trans_obj (Derives.andR h)
      (binary_congr_right .add (lenT a) _ _ (unary_congr_obj .len _ _ he))))

theorem rowLen_half {n:Nat}(y p b T a C:Term n):
    Derives [] (.imp (rowLenF (mspT y C1) p b T a C) (rowLenF y p b T a C)):=by
  apply Derives.impI;apply Derives.impI
  let v:=mspT y C1
  let Γ:List (Form n):=[rowFit y a C,rowLenF v p b T a C]
  have h:Derives Γ (rowFit y a C):=Derives.hyp (by simp [Γ])
  have hi:Derives Γ (rowLenF v p b T a C):=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq y C0)))
  · have he:Derives (.eq y C0::Γ) (.eq y C0):=Derives.hyp (by simp)
    have hf:=rowFit_transport y C0 a C he (wcons _ h)
    exact rowLenGoal_transport C0 y p b T a C (eq_symm_object he) (Derives.impE (weak0 (rowLen_base p b T a C)) hf)
  · let Δ:List (Form n):=.not (.eq y C0)::Γ
    have hn:Derives Δ (.not (.eq y C0)):=Derives.hyp (by simp [Δ])
    have hl:=Derives.impE (weak0 (len_half_obj y)) hn
    have hlen : Derives Δ (.eq (addT (lenT a) (lenT y)) (succT (addT (lenT a) (lenT v)))):=by
      exact eq_trans_obj (binary_congr_right .add (lenT a) _ _ hl) (weak0 (add_succ_obj _ _))
    have hf:=replace_le_left (unary_congr_obj .succ _ _ hlen) (wcons _ (Derives.andR h))
    have hf0:=le_trans _ _ _ (mono_apply _ _ (weak0 (refl_source (succT (addT (lenT a) (lenT v)))))) hf
    have hv:Derives Δ (rowFit v a C):=Derives.andI (wcons _ (Derives.andL h)) hf0
    have hh:=Derives.impE (wcons _ hi) hv
    let z:=rowLoopT v p b T a C
    let next:=rowStepT z v p b T a C
    have hstep:=rowStep_local z v p b T a C (Derives.andL hh)
    have hnext:Derives Δ (.eq (lenT next) (addT (lenT a) (lenT y))):=
      eq_trans_obj (Derives.andL hstep) (eq_trans_obj (unary_congr_obj .succ _ _ (Derives.andR hh)) (eq_symm_object hlen))
    have hc:=length_strict_numeric next C (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hnext)) (wcons _ (Derives.andR h)))
    have hrec:=rowLoop_half y p b T a C hn hc
    have hnextNZ:Derives Δ (.not (.eq next C0)):=by
      apply Derives.notI
      have he:Derives (.eq next C0::Δ) (.eq next C0):=Derives.hyp (by simp)
      have hz:=eq_trans_obj (binary_congr_left .msp _ _ (lenT z) he)
        (Derives.impE (weak0 (zeroPersist_at C0 C0 (lenT z))) (Derives.andI (weak0 (zero_le_term _)) (weak0 (msp_zero_obj C0))))
      exact zero_one_false (eq_trans_obj (eq_symm_object hz) (wcons _ (Derives.andR (Derives.andR hstep))))
    exact Derives.andI (nonzero_transport _ _ hrec hnextNZ)
      (eq_trans_obj (unary_congr_obj .len _ _ hrec) hnext)

def rowLenO : OpenFormula 6 :=
  .imp (.and (.not (.eq (.var 4) C0)) (.le (succT (addT (lenT (.var 4)) (lenT (.var 0)))) (lenT (.var 5))))
    (.and (.not (.eq (rowLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) C0))
      (.eq (lenT (rowLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
        (addT (lenT (.var 4)) (lenT (.var 0)))))
theorem rowLen_sub {n m:Nat}(s:Sub n m)(y p b T a C:Term n):
    subst s (rowLenF y p b T a C)=rowLenF (substTerm s y) (substTerm s p)
      (substTerm s b) (substTerm s T) (substTerm s a) (substTerm s C):=by
  unfold rowLenF rowLenGoal rowFit
  simp only [subst,subst_const_zero,subst_succT,subst_lenT,addT,subst_binary]
  change Form.imp _ (Form.and (Form.not (Form.eq (.app rowLoop (fun j=>substTerm s (args6 y p b T a C j))) C0)) _) =_
  simp only [rowLoopT,subst_args6,substTerm]
theorem rowLen_paid : Derives [] (.all (embedOpen rowLenO)) := by
  have hE:embedOpen rowLenO=rowLenF (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5):=rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction rowLenO)) ?_) ?_
  · unfold pindBase instanceOf;rw [hE,rowLen_sub]
    exact rowLen_base _ _ _ _ _
  · apply Derives.allI
    unfold pindParent;rw [hE,rowLen_sub]
    simpa only [substTerm,msT_eq] using rowLen_half (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem rowLen_at {n:Nat}(y p b T a C:Term n):Derives [] (rowLenF y p b T a C):=by
  have h:=reopen_first _ rowLen_paid
  change Derives [] (rowLenF (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) at h
  have hs:=Derives.sub (args6 y p b T a C) h
  rw [rowLen_sub] at hs;exact hs
#print axioms rowLen_base
#print axioms rowLen_half
#print axioms rowLen_at
#print axioms length_strict_numeric
#print axioms rowLoop_zero
#print axioms rowLoop_digit
#print axioms rowLoop_half
#print axioms subst_args6
#print axioms subst_args7
#print axioms rowStep_expand
#print axioms rowStep_local
#print axioms rowStep_old
#print axioms append_expand
#print axioms marker_weight
#print axioms marker_index
#print axioms marker_top
#print axioms tail_one_len
#print axioms append_false_expr
#print axioms append_true_expr
#print axioms add_marker_tail
#print axioms append_tail
#print axioms append_digit
#print axioms append_new_bit
#print axioms append_new_marker
#print axioms append_length
#print axioms append_earlier_bit
#print axioms oldEq_expand
#print axioms oldEq_boolean
#print axioms boolProduct_one
#print axioms oldEq_correct
#print axioms oldEq_zero
#print axioms rowBit_expand
#print axioms rowBit_boolean
#print axioms rowBit_correct
#print axioms rowBit_zero
#print axioms rowBit_unique
#print axioms rowBit_exists_paid
#print axioms archived_rowBit_correct
end
end R2177
