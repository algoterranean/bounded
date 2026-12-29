namespace R2185Pack
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154
open R2169 R2177 R2177Bits D2162 D2170 D2178 R2185 R2185Bits
noncomputable section
set_option maxHeartbeats 8000000
-- Literal R2161 packCode, with no changes to its common cap.
def packCode : Code 4 := .compose
  (.app outerLoop ![.var 0,.var 1,.var 2,.var 3,mul two (sh (.var 0) (.var 2))])
def packT {n:Nat}(q b y T:Term n):Term n:=quaternary packCode q b y T
def packCap {n:Nat}(q y:Term n):Term n:=mulT C2 (smashT q y)
theorem pack_expand {n:Nat}(q b y T:Term n):
    Derives [] (.eq (packT q b y T) (outerLoopT q b y T (packCap q y))) :=by
  let t:Term 4:=.app outerLoop ![.var 0,.var 1,.var 2,.var 3,mul two (sh (.var 0) (.var 2))]
  let s:Sub 4 n:=Fin.cases q (Fin.cases b (Fin.cases y (fun _=>T)))
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=outerLoopT q b y T (packCap q y):=by
    unfold t outerLoopT
    change Term.app outerLoop _=Term.app outerLoop _
    congr;funext j
    have hj:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases hj with h|h|h|h|h
    · subst j;rfl
    · subst j;rfl
    · subst j;rfl
    · subst j;rfl
    · subst j
      change substTerm s (mul two (sh (.var 0) (.var 2)))=packCap q y
      rw [←mulT_eq,←Z2163.smashT_eq]
      simp only [packCap,mulT,smashT,subst_binary,subst_two_hist,substTerm,s]
      rfl
  have h1:Derives [] (.eq (packT q b y T) (substTerm s t)) :=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,packT,packCode,t,quaternary,s] using ht
  rw [he] at h1;exact h1

-- The exact common cap has precisely two bits more than the rectangle payload.
theorem packCap_len {n:Nat}(q y:Term n):
    Derives [] (.eq (lenT (packCap q y)) (succT (outerSize q y))):=by
  let X:=smashT q y
  have hr:=rectangle_at q y
  have hl:=Derives.andL (Derives.andR (rectangle_at X C1))
  have he:=eq_symm_object (Derives.andR (Derives.andR hr))
  have hmul:=eq_trans_obj (binary_congr_right .mul (lenT X) _ _ (R2169.lenOne (m:=n)))
    (Z2163.mulOneRight (lenT X))
  have hs:=eq_trans_obj hl (eq_trans_obj (unary_congr_obj .succ _ _ hmul)
    (unary_congr_obj .succ _ _ (Derives.andL (Derives.andR hr))))
  exact eq_trans_obj (unary_congr_obj .len _ _ he) hs
theorem packFit {n:Nat}(q y:Term n):Derives [] (outerFit q y (packCap q y)):=
  replace_le_right (eq_symm_object (packCap_len q y)) (refl_source _)

theorem pack_length {n:Nat}(q b y T:Term n):
    Derives [] (.and (.not (.eq (packT q b y T) C0)) (.eq (lenT (packT q b y T)) (outerSize q y))):=by
  have h:=Derives.impE (outerLen_at q b y T (packCap q y)) (packFit q y)
  have he:=pack_expand q b y T
  exact Derives.andI (nonzero_transport _ _ he (Derives.andL h))
    (eq_trans_obj (unary_congr_obj .len _ _ he) (Derives.andR h))
theorem pack_marker {n:Nat}(q b y T:Term n):
    Derives [] (.eq (mspT (packT q b y T) (mulT (lenT q) (lenT y))) C1):=by
  let W:=packT q b y T
  have h:=pack_length q b y T
  have htop:=marker_top W (Derives.andL h)
  have hidx:=succ_inj_source _ _ (eq_trans_obj (eq_symm_object (marker_index W (Derives.andL h))) (Derives.andR h))
  exact eq_trans_obj (binary_congr_right .msp W _ _ (eq_symm_object hidx)) htop
theorem packCell {n:Nat}(q b y T p j:Term n):Derives [] (.imp
    (.and (.le C1 T) (.and (strictF (lenT p) (lenT q)) (strictF j (lenT y))))
    (.eq (bitT (packT q b y T) (cellIndex p y j)) (rowBitT p b T j))):=by
  apply Derives.impI
  let H:Form n:=.and (.le C1 T) (.and (strictF (lenT p) (lenT q)) (strictF j (lenT y)))
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hf:Derives [H] (outerCellFit q y T (packCap q y) p j):=
    Derives.andI (weak0 (packFit q y)) h
  have hc:=Derives.impE (weak0 (outerCell_at q b y T (packCap q y) p j)) hf
  exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ _ (weak0 (pack_expand q b y T)))) hc
theorem archived_packCell : Archived.PrintedProvable (Archived.closeAll (.imp
    (.and (.le C1 (.var 3:Term 6)) (.and (strictF (lenT (.var 4)) (lenT (.var 0))) (strictF (.var 5) (lenT (.var 2)))))
    (.eq (bitT (packT (.var 0) (.var 1) (.var 2) (.var 3)) (cellIndex (.var 4) (.var 2) (.var 5)))
      (rowBitT (.var 4) (.var 1) (.var 3) (.var 5))))) :=
  exact_archived_transfer _ (packCell _ _ _ _ _ _)
theorem archived_pack_length : Archived.PrintedProvable (Archived.closeAll (.and
    (.not (.eq (packT (.var 0:Term 4) (.var 1) (.var 2) (.var 3)) C0))
    (.eq (lenT (packT (.var 0) (.var 1) (.var 2) (.var 3))) (outerSize (.var 0) (.var 2))))) :=
  exact_archived_transfer _ (pack_length _ _ _ _)
-- Whole rectangle cell correctness expressed directly as the historical
-- one-hot predicate, and every covered row has an explicit hot column.
def cellBit {n:Nat}(q b y T p j:Term n):Term n:=bitT (packT q b y T) (cellIndex p y j)
def cellGuard {n:Nat}(q y T p j:Term n):Form n:=
  .and (.le C1 T) (.and (strictF (lenT p) (lenT q)) (strictF j (lenT y)))
theorem pack_hot_iff {n:Nat}(q b y T p j:Term n):Derives [] (.imp (cellGuard q y T p j)
    (.and (.imp (.eq (cellBit q b y T p j) C1) (.eq (paidT p b T) j))
          (.imp (.eq (paidT p b T) j) (.eq (cellBit q b y T p j) C1)))) :=by
  apply Derives.impI
  let H:=cellGuard q y T p j
  have h:Derives [H] H:=Derives.hyp (by simp)
  have he:=Derives.impE (weak0 (packCell q b y T p j)) h
  apply Derives.andI
  · apply Derives.impI
    have ht:Derives [.eq (cellBit q b y T p j) C1,H] (.eq (cellBit q b y T p j) C1):=Derives.hyp (by simp)
    exact Derives.impE (Derives.andL (weak0 (rowBit_correct p b T j))) (eq_trans_obj (eq_symm_object (wcons _ he)) ht)
  · apply Derives.impI
    have ht:Derives [.eq (paidT p b T) j,H] (.eq (paidT p b T) j):=Derives.hyp (by simp)
    exact eq_trans_obj (wcons _ he) (Derives.impE (Derives.andR (weak0 (rowBit_correct p b T j))) ht)
theorem pack_zero_iff {n:Nat}(q b y T p j:Term n):Derives [] (.imp (cellGuard q y T p j)
    (.and (.imp (.eq (cellBit q b y T p j) C0) (.not (.eq (paidT p b T) j)))
          (.imp (.not (.eq (paidT p b T) j)) (.eq (cellBit q b y T p j) C0)))) :=by
  apply Derives.impI
  let H:=cellGuard q y T p j
  have h:Derives [H] H:=Derives.hyp (by simp)
  have he:=Derives.impE (weak0 (packCell q b y T p j)) h
  apply Derives.andI
  · apply Derives.impI
    have ht:Derives [.eq (cellBit q b y T p j) C0,H] (.eq (cellBit q b y T p j) C0):=Derives.hyp (by simp)
    exact Derives.impE (Derives.andL (weak0 (rowBit_zero p b T j))) (eq_trans_obj (eq_symm_object (wcons _ he)) ht)
  · apply Derives.impI
    have ht:Derives [.not (.eq (paidT p b T) j),H] (.not (.eq (paidT p b T) j)):=Derives.hyp (by simp)
    exact eq_trans_obj (wcons _ he) (Derives.impE (Derives.andR (weak0 (rowBit_zero p b T j))) ht)
theorem pack_hot_exists {n:Nat}(q b y T p:Term n):Derives [] (.imp
    (.and (.le C1 T) (.and (strictF (lenT p) (lenT q)) (.eq (lenT y) (succT T))))
    (.and (strictF (paidT p b T) (lenT y)) (.eq (cellBit q b y T p (paidT p b T)) C1))):=by
  apply Derives.impI
  let H:Form n:=.and (.le C1 T) (.and (strictF (lenT p) (lenT q)) (.eq (lenT y) (succT T)))
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hp:=Derives.impE (weak0 (rowBit_exists_paid p b T y)) (Derives.andR (Derives.andR h))
  have hr:=Derives.impE (Derives.andL (weak0 (succ_order_obj (paidT p b T) (lenT y)))) (Derives.andL hp)
  have hg:Derives [H] (cellGuard q y T p (paidT p b T)):=Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h)) hr)
  have he:=Derives.impE (weak0 (pack_hot_iff q b y T p (paidT p b T))) hg
  exact Derives.andI hr (Derives.impE (Derives.andR he) (Derives.eqRefl _))
theorem pack_hot_unique {n:Nat}(q b y T p j k:Term n):Derives [] (.imp
    (.and (cellGuard q y T p j) (.and (cellGuard q y T p k)
      (.and (.eq (cellBit q b y T p j) C1) (.eq (cellBit q b y T p k) C1)))) (.eq j k)):=by
  apply Derives.impI
  let H:Form n:=.and (cellGuard q y T p j) (.and (cellGuard q y T p k)
      (.and (.eq (cellBit q b y T p j) C1) (.eq (cellBit q b y T p k) C1)))
  have h:Derives [H] H:=Derives.hyp (by simp)
  have he:=Derives.impE (weak0 (pack_hot_iff q b y T p j)) (Derives.andL h)
  have he2:=Derives.impE (weak0 (pack_hot_iff q b y T p k)) (Derives.andL (Derives.andR h))
  exact eq_trans_obj (eq_symm_object (Derives.impE (Derives.andL he) (Derives.andL (Derives.andR (Derives.andR h)))))
    (Derives.impE (Derives.andL he2) (Derives.andR (Derives.andR (Derives.andR h))))
#print axioms pack_hot_iff
#print axioms pack_zero_iff
#print axioms pack_hot_exists
#print axioms pack_hot_unique
#print axioms pack_expand
#print axioms packCap_len
#print axioms packFit
#print axioms pack_length
#print axioms pack_marker
#print axioms packCell
#print axioms archived_packCell
#print axioms archived_pack_length
end
end R2185Pack
