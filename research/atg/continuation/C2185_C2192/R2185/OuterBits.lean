namespace R2185Bits
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154
open R2169 R2177 R2177Bits D2162 D2170 D2178 R2185
noncomputable section
set_option maxHeartbeats 8000000

theorem outerHalfFacts {n:Nat}{Γ:List (Form n)}(q b y T C:Term n)
    (h:Derives Γ (outerFit q y C))(hn:Derives Γ (.not (.eq q C0))):
    let v:=mspT q C1
    let a:=outerLoopT v b y T C
    Derives Γ (.and (outerFit v y C)
      (.and (rowFit y a C)
      (.and (.eq (indexZ a) (mulT (lenT v) (lenT y)))
            (.eq (outerLoopT q b y T C) (rowLoopT y v b T a C))))) :=by
  let v:=mspT q C1
  let a:=outerLoopT v b y T C
  let r:=rowLoopT y v b T a C
  let next:=outerStepT a v b y T C
  have hs:=outerSize_step q y hn
  have hsum:=replace_le_left (unary_congr_obj .succ _ _ hs) h
  have hsmall:=Derives.impE (Derives.andR (weak0 (shift_source (outerSize v y) (addT (outerSize v y) (lenT y))) (Γ:=Γ)))
    (weak0 (Derives.andL (addBounds_source (outerSize v y) (lenT y))))
  have hf:Derives Γ (outerFit v y C):=le_trans _ _ _ hsmall hsum
  have hp:=Derives.impE (weak0 (outerLen_at v b y T C)) hf
  have hlen:=binary_congr_left .add _ _ (lenT y) (Derives.andR hp)
  have hrow:Derives Γ (rowFit y a C):=Derives.andI (Derives.andL hp)
    (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hlen)) hsum)
  have hr:=Derives.impE (weak0 (rowLen_at y v b T a C)) hrow
  have he:=weak0 (outerStep_expand a v b y T C) (Γ:=Γ)
  have hnext:Derives Γ (.eq (lenT next) (outerSize q y)):=
    eq_trans_obj (unary_congr_obj .len _ _ he) (eq_trans_obj (Derives.andR hr) (eq_trans_obj hlen (eq_symm_object hs)))
  have hc:=length_strict_numeric next C (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hnext)) h)
  have hrec:=outerLoop_half q b y T C hn hc
  have hi:=succ_inj_source _ _ (eq_trans_obj (eq_symm_object (marker_index a (Derives.andL hp))) (Derives.andR hp))
  exact Derives.andI hf (Derives.andI hrow (Derives.andI hi (eq_trans_obj hrec he)))

def cellIndex {n:Nat}(p y j:Term n):Term n:=addT (mulT (lenT p) (lenT y)) j
theorem cell_before {n:Nat}{Γ:List (Form n)}(p v y j:Term n)
    (hp:Derives Γ (strictF (lenT p) (lenT v)))(hj:Derives Γ (strictF j (lenT y))):
    Derives Γ (strictF (cellIndex p y j) (mulT (lenT v) (lenT y))) :=by
  have hp1:=succ_le_intro _ _ (Derives.andL hp) (Derives.andR hp)
  have hm:=mul_mono (succT (lenT p)) (lenT v) (lenT y) (lenT y) hp1 (weak0 (refl_source _))
  have hm2:=replace_le_left (weak0 (mulSuccLeft_at (lenT p) (lenT y))) hm
  have hs:=add_strict_right (mulT (lenT p) (lenT y)) j (lenT y) hj
  have hstep:=succ_le_intro _ _ (Derives.andL hs) (Derives.andR hs)
  exact Derives.impE (Derives.andL (weak0 (succ_order_obj _ _))) (le_trans _ _ _ hstep hm2)

def outerCellFit {n:Nat}(q y T C p j:Term n):Form n:=
  .and (outerFit q y C) (.and (.le C1 T) (.and (strictF (lenT p) (lenT q)) (strictF j (lenT y))))
def outerCellGoal {n:Nat}(q b y T C p j:Term n):Form n:=
  .eq (bitT (outerLoopT q b y T C) (cellIndex p y j)) (rowBitT p b T j)
def outerCellF {n:Nat}(q b y T C p j:Term n):Form n:=.imp (outerCellFit q y T C p j) (outerCellGoal q b y T C p j)
theorem outerCell_base {n:Nat}(b y T C p j:Term n):Derives [] (outerCellF C0 b y T C p j):=by
  apply Derives.impI
  let H:=outerCellFit C0 y T C p j
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hp:=Derives.andL (Derives.andR (Derives.andR h))
  have hl:=replace_le_right (weak0 len_zero_obj) (Derives.andL hp)
  have he:=eq_trans_obj (Derives.impE (weak0 (zeroLe_source _)) hl) (eq_symm_object (weak0 len_zero_obj))
  exact Derives.falseE (Derives.notE (Derives.andR hp) he)
theorem outerCell_half {n:Nat}(q b y T C p j:Term n):
    Derives [] (.imp (outerCellF (mspT q C1) b y T C p j) (outerCellF q b y T C p j)):=by
  apply Derives.impI;apply Derives.impI
  let v:=mspT q C1
  let a:=outerLoopT v b y T C
  let r:=rowLoopT y v b T a C
  let Γ:List (Form n):=[outerCellFit q y T C p j,outerCellF v b y T C p j]
  have h:Derives Γ (outerCellFit q y T C p j):=Derives.hyp (by simp [Γ])
  have ih:Derives Γ (outerCellF v b y T C p j):=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
    have hf:=outerFit_transport q C0 y C he (wcons _ (Derives.andL h))
    have hp:=strict_transport _ _ _ _ (Derives.eqRefl _) (unary_congr_obj .len _ _ he)
      (wcons _ (Derives.andL (Derives.andR (Derives.andR h))))
    have hh:=Derives.impE (weak0 (outerCell_base b y T C p j))
      (Derives.andI hf (Derives.andI (wcons _ (Derives.andL (Derives.andR h))) (Derives.andI hp
        (wcons _ (Derives.andR (Derives.andR (Derives.andR h)))))))
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ _ (outerLoop_congr q C0 b y T C he))) hh
  · let Δ:List (Form n):=.not (.eq q C0)::Γ
    have hn:Derives Δ (.not (.eq q C0)):=Derives.hyp (by simp [Δ])
    have facts:=outerHalfFacts q b y T C (wcons _ (Derives.andL h)) hn
    have hf:=Derives.andL facts
    have hrow:=Derives.andL (Derives.andR facts)
    have hidx:=Derives.andL (Derives.andR (Derives.andR facts))
    have hrec:=Derives.andR (Derives.andR (Derives.andR facts))
    have hT:=wcons (.not (.eq q C0)) (Derives.andL (Derives.andR h))
    have hj:=wcons (.not (.eq q C0)) (Derives.andR (Derives.andR (Derives.andR h)))
    have hp:=strict_transport _ _ _ _ (Derives.eqRefl _) (Derives.impE (weak0 (len_half_obj q)) hn)
      (wcons _ (Derives.andL (Derives.andR (Derives.andR h))))
    have hpLe:=Derives.impE (Derives.andL (weak0 (shift_source (lenT p) (lenT v))))
      (succ_le_intro _ _ (Derives.andL hp) (Derives.andR hp))
    have hbit:=unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (cellIndex p y j) hrec)
    apply Derives.orE (weak0 (em_obj (.eq (lenT p) (lenT v))))
    · have he:Derives (.eq (lenT p) (lenT v)::Δ) (.eq (lenT p) (lenT v)):=Derives.hyp (by simp)
      have hpos:=binary_congr_left .add _ _ j
        (eq_trans_obj (binary_congr_left .mul _ _ (lenT y) he) (eq_symm_object (wcons _ hidx)))
      have h1:=eq_trans_obj (wcons _ hbit) (unary_congr_obj bit0Code _ _
        (binary_congr_right .msp r _ _ hpos))
      have h2:=Derives.impE (weak0 (rowNew_at y v b T a C j)) (Derives.andI (wcons (.eq (lenT p) (lenT v)) hrow) (wcons _ hj))
      have heq:=eq_symm_object (rowBit_equal_length p v b T j he (wcons _ hT))
      exact eq_trans_obj h1 (eq_trans_obj h2 heq)
    · let Ξ:=.not (.eq (lenT p) (lenT v))::Δ
      have hne:Derives Ξ (.not (.eq (lenT p) (lenT v))):=Derives.hyp (by simp [Ξ])
      have hs:Derives Ξ (strictF (lenT p) (lenT v)):=Derives.andI (wcons _ hpLe) hne
      have hpos:=strict_transport _ _ _ _ (Derives.eqRefl _) (eq_symm_object (wcons _ hidx)) (cell_before p v y j hs (wcons _ hj))
      have hprev:=Derives.impE (weak0 (rowOld_at y v b T a C (cellIndex p y j))) (Derives.andI (wcons _ hrow) hpos)
      have hc:=Derives.impE (wcons _ (wcons _ ih)) (Derives.andI (wcons _ hf) (Derives.andI (wcons _ hT)
        (Derives.andI hs (wcons _ hj))))
      exact eq_trans_obj (wcons _ hbit) (eq_trans_obj hprev hc)

def outerCellO : OpenFormula 7 :=
  .imp (.and (.le (succT (outerSize (.var 0) (.var 2))) (lenT (.var 4)))
    (.and (.le C1 (.var 3))
      (.and (.and (.le (lenT (.var 5)) (lenT (.var 0))) (.not (.eq (lenT (.var 5)) (lenT (.var 0)))))
        (.and (.le (.var 6) (lenT (.var 2))) (.not (.eq (.var 6) (lenT (.var 2))))))))
    (.eq (bitT (outerLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (cellIndex (.var 5) (.var 2) (.var 6)))
      (rowBitT (.var 5) (.var 1) (.var 3) (.var 6)))
theorem outerCell_sub {n m:Nat}(s:Sub n m)(q b y T C p j:Term n):
    subst s (outerCellF q b y T C p j)=outerCellF (substTerm s q) (substTerm s b)
      (substTerm s y) (substTerm s T) (substTerm s C) (substTerm s p) (substTerm s j):=by
  unfold outerCellF outerCellFit outerFit outerCellGoal outerSize strictF cellIndex bitT
  simp only [subst,subst_const_one,subst_succT,subst_lenT,mulT,addT,mspT,subst_binary,subst_unary,rowBitT,subst_quaternary]
  simp only [outerLoopT,substTerm,subst_args5]
theorem outerCell_paid : Derives [] (.all (embedOpen outerCellO)):=by
  have hE:embedOpen outerCellO=outerCellF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6):=rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction outerCellO)) ?_) ?_
  · unfold pindBase instanceOf;rw [hE,outerCell_sub];exact outerCell_base _ _ _ _ _ _
  · apply Derives.allI
    unfold pindParent;rw [hE,outerCell_sub]
    simpa only [substTerm,msT_eq] using outerCell_half (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem outerCell_at {n:Nat}(q b y T C p j:Term n):Derives [] (outerCellF q b y T C p j):=by
  have h:=reopen_first _ outerCell_paid
  change Derives [] (outerCellF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) at h
  have hs:=Derives.sub (args7 q b y T C p j) h
  rw [outerCell_sub] at hs;exact hs
theorem archived_outerCell:Archived.PrintedProvable (Archived.closeAll
  (outerCellF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))):=
  exact_archived_transfer _ (outerCell_at _ _ _ _ _ _ _)
#print axioms outerHalfFacts
#print axioms cell_before
#print axioms outerCell_base
#print axioms outerCell_half
#print axioms outerCell_at
#print axioms archived_outerCell
end
end R2185Bits
