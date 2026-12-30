import R2177RowObject
namespace R2177Bits
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 R2169 R2177
noncomputable section
set_option maxHeartbeats 6000000
theorem rowHalfFacts {n:Nat}{Γ:List (Form n)}(y p b T a C:Term n)
    (h:Derives Γ (rowFit y a C))(hn:Derives Γ (.not (.eq y C0))):
    let v:=mspT y C1
    let z:=rowLoopT v p b T a C
    let next:=rowStepT z v p b T a C
    Derives Γ (.and (rowFit v a C)
      (.and (.not (.eq z C0))
      (.and (.eq (indexZ z) (addT (indexZ a) (lenT v)))
            (.eq (rowLoopT y p b T a C) next)))):=by
  let v:=mspT y C1
  let z:=rowLoopT v p b T a C
  let next:=rowStepT z v p b T a C
  have hl:=Derives.impE (weak0 (len_half_obj y)) hn
  have hlen : Derives Γ (.eq (addT (lenT a) (lenT y)) (succT (addT (lenT a) (lenT v)))):=
    eq_trans_obj (binary_congr_right .add (lenT a) _ _ hl) (weak0 (add_succ_obj _ _))
  have hf:=replace_le_left (unary_congr_obj .succ _ _ hlen) (Derives.andR h)
  have hf0:=le_trans _ _ _ (mono_apply _ _ (weak0 (refl_source (succT (addT (lenT a) (lenT v)))))) hf
  have hv:Derives Γ (rowFit v a C):=Derives.andI (Derives.andL h) hf0
  have hh:=Derives.impE (weak0 (rowLen_at v p b T a C)) hv
  have hstep:=rowStep_local z v p b T a C (Derives.andL hh)
  have hnext:Derives Γ (.eq (lenT next) (addT (lenT a) (lenT y))):=
    eq_trans_obj (Derives.andL hstep) (eq_trans_obj (unary_congr_obj .succ _ _ (Derives.andR hh)) (eq_symm_object hlen))
  have hc:=length_strict_numeric next C (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hnext)) (Derives.andR h))
  have hrec:=rowLoop_half y p b T a C hn hc
  have hi:=eq_trans_obj (eq_symm_object (marker_index z (Derives.andL hh))) (Derives.andR hh)
  have hi2:=eq_trans_obj hi (eq_trans_obj (binary_congr_left .add _ _ (lenT v) (marker_index a (Derives.andL h)))
    (weak0 (Z2163.addSuccLeft (indexZ a) (lenT v))))
  have hp:=succ_inj_source _ _ hi2
  exact Derives.andI hv (Derives.andI (Derives.andL hh) (Derives.andI hp hrec))
theorem add_strict_right {n:Nat}{Γ:List (Form n)}(a i j:Term n)(h:Derives Γ (strictF i j)):
    Derives Γ (strictF (addT a i) (addT a j)):=by
  have hs:=succ_le_intro i j (Derives.andL h) (Derives.andR h)
  have ha:=Derives.impE (weak0 (addR_source a (succT i) j)) hs
  have he:=weak0 (add_succ_obj a i) (Γ:=Γ)
  exact Derives.impE (Derives.andL (weak0 (succ_order_obj (addT a i) (addT a j)))) (replace_le_left he ha)

def rowBitFit {n:Nat}(y a C j:Term n):Form n:=.and (rowFit y a C) (strictF j (lenT y))
def rowNewGoal {n:Nat}(y p b T a C j:Term n):Form n:=
  .eq (bitT (rowLoopT y p b T a C) (addT (indexZ a) j)) (rowBitT p b T j)
def rowNewF {n:Nat}(y p b T a C j:Term n):Form n:=.imp (rowBitFit y a C j) (rowNewGoal y p b T a C j)
theorem rowNew_base {n:Nat}(p b T a C j:Term n):Derives [] (rowNewF C0 p b T a C j):=by
  apply Derives.impI
  let H:=rowBitFit C0 a C j
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hl:=replace_le_right (weak0 len_zero_obj) (Derives.andL (Derives.andR h))
  have he:=Derives.impE (weak0 (zeroLe_source j)) hl
  have hf:=eq_trans_obj he (eq_symm_object (weak0 len_zero_obj))
  exact Derives.falseE (Derives.notE (Derives.andR (Derives.andR h)) hf)
theorem rowBit_congr_last {n:Nat}{Γ:List (Form n)}(p b T j k:Term n)(h:Derives Γ (.eq j k)):
    Derives Γ (.eq (rowBitT p b T j) (rowBitT p b T k)):=by
  let P:Form (n+1):=.eq (weaken (rowBitT p b T j)) (rowBitT (weaken p) (weaken b) (weaken T) (.var 0))
  have hp(t:Term n):instanceOf P t=.eq (rowBitT p b T j) (rowBitT p b T t):=by
    unfold P instanceOf subst
    rw [subst_weaken_term]
    simp only [rowBitT,subst_quaternary,subst_weaken_term,substTerm,plug];rfl
  rw [←hp k]
  apply Derives.eqReplace P j k h
  rw [hp j];exact Derives.eqRefl _
theorem rowNew_half {n:Nat}(y p b T a C j:Term n):
    Derives [] (.imp (rowNewF (mspT y C1) p b T a C j) (rowNewF y p b T a C j)):=by
  apply Derives.impI;apply Derives.impI
  let v:=mspT y C1
  let z:=rowLoopT v p b T a C
  let next:=rowStepT z v p b T a C
  let Γ:List (Form n):=[rowBitFit y a C j,rowNewF v p b T a C j]
  have h:Derives Γ (rowBitFit y a C j):=Derives.hyp (by simp [Γ])
  have ih:Derives Γ (rowNewF v p b T a C j):=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq y C0)))
  · have he:Derives (.eq y C0::Γ) (.eq y C0):=Derives.hyp (by simp)
    have hf:=rowFit_transport y C0 a C he (wcons _ (Derives.andL h))
    have hs:=strict_transport j (lenT y) j (lenT C0) (Derives.eqRefl _) (unary_congr_obj .len _ _ he) (wcons _ (Derives.andR h))
    have hh:=Derives.impE (weak0 (rowNew_base p b T a C j)) (Derives.andI hf hs)
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ _ (rowLoop_congr y C0 p b T a C he))) hh
  · let Δ:List (Form n):=.not (.eq y C0)::Γ
    have hn:Derives Δ (.not (.eq y C0)):=Derives.hyp (by simp [Δ])
    have hfacts:=rowHalfFacts y p b T a C (wcons _ (Derives.andL h)) hn
    have hf:=Derives.andL hfacts
    have hz:=Derives.andL (Derives.andR hfacts)
    have hidx:=Derives.andL (Derives.andR (Derives.andR hfacts))
    have hrec:=Derives.andR (Derives.andR (Derives.andR hfacts))
    have hstep:=rowStep_local z v p b T a C hz
    have hl:=Derives.impE (weak0 (len_half_obj y)) hn
    have hj:=strict_transport j (lenT y) j (succT (lenT v)) (Derives.eqRefl _) hl (wcons _ (Derives.andR h))
    have hle:=Derives.impE (Derives.andL (weak0 (shift_source j (lenT v))))
      (succ_le_intro _ _ (Derives.andL hj) (Derives.andR hj))
    have hbit:=unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (addT (indexZ a) j) hrec)
    apply Derives.orE (weak0 (em_obj (.eq j (lenT v))))
    · have he:Derives (.eq j (lenT v)::Δ) (.eq j (lenT v)):=Derives.hyp (by simp)
      have hpos:=eq_trans_obj (binary_congr_right .add (indexZ a) _ _ he) (eq_symm_object (wcons _ hidx))
      have h1:=eq_trans_obj (wcons _ hbit) (unary_congr_obj bit0Code _ _
        (binary_congr_right .msp next _ _ hpos))
      have h2:=Derives.andL (Derives.andR (wcons (.eq j (lenT v)) hstep))
      have heq:=eq_symm_object (rowBit_congr_last p b T j (lenT v) he)
      exact eq_trans_obj h1 (eq_trans_obj h2 heq)
    · have hne:Derives (.not (.eq j (lenT v))::Δ) (.not (.eq j (lenT v))):=Derives.hyp (by simp)
      have hs:Derives (.not (.eq j (lenT v))::Δ) (strictF j (lenT v)):=Derives.andI (wcons _ hle) hne
      have hpos:=strict_transport _ _ _ _ (Derives.eqRefl _) (eq_symm_object (wcons _ hidx)) (add_strict_right (indexZ a) j _ hs)
      have hp:=rowStep_old z v p b T a C (addT (indexZ a) j) (wcons _ hz) hpos
      have hc:=Derives.impE (wcons _ (wcons _ ih)) (Derives.andI (wcons _ hf) hs)
      exact eq_trans_obj (wcons _ hbit) (eq_trans_obj hp hc)
def rowNewO : OpenFormula 7 :=
  .imp (.and (.and (.not (.eq (.var 4) C0)) (.le (succT (addT (lenT (.var 4)) (lenT (.var 0)))) (lenT (.var 5))))
    (.and (.le (.var 6) (lenT (.var 0))) (.not (.eq (.var 6) (lenT (.var 0))))))
    (.eq (bitT (rowLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (addT (indexZ (.var 4)) (.var 6)))
      (rowBitT (.var 1) (.var 2) (.var 3) (.var 6)))
theorem rowNew_sub {n m:Nat}(s:Sub n m)(y p b T a C j:Term n):
    subst s (rowNewF y p b T a C j)=rowNewF (substTerm s y) (substTerm s p)
      (substTerm s b) (substTerm s T) (substTerm s a) (substTerm s C) (substTerm s j):=by
  unfold rowNewF rowBitFit rowFit rowNewGoal strictF bitT indexZ
  simp only [subst,subst_const_zero,subst_const_one,subst_succT,subst_lenT,addT,mspT,subst_binary,subst_unary,rowBitT,subst_quaternary]
  simp only [rowLoopT,substTerm,subst_args6]
theorem rowNew_paid:Derives [] (.all (embedOpen rowNewO)):=by
  have hE:embedOpen rowNewO=rowNewF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6):=rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction rowNewO)) ?_) ?_
  · unfold pindBase instanceOf;rw [hE,rowNew_sub]
    exact rowNew_base _ _ _ _ _ _
  · apply Derives.allI
    unfold pindParent;rw [hE,rowNew_sub]
    simpa only [substTerm,msT_eq] using rowNew_half (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem rowNew_at {n:Nat}(y p b T a C j:Term n):Derives [] (rowNewF y p b T a C j):=by
  have h:=reopen_first _ rowNew_paid
  change Derives [] (rowNewF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) at h
  have hs:=Derives.sub (Fin.cases y (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (Fin.cases C (fun _=>j))))))) h
  rw [rowNew_sub] at hs;exact hs
-- Every lower preexisting payload bit is preserved throughout the complete row.
def rowOldFit {n:Nat}(y a C i:Term n):Form n:=.and (rowFit y a C) (strictF i (indexZ a))
def rowOldGoal {n:Nat}(y p b T a C i:Term n):Form n:=
  .eq (bitT (rowLoopT y p b T a C) i) (bitT a i)
def rowOldF {n:Nat}(y p b T a C i:Term n):Form n:=.imp (rowOldFit y a C i) (rowOldGoal y p b T a C i)
theorem rowOld_base {n:Nat}(p b T a C i:Term n):Derives [] (rowOldF C0 p b T a C i):=by
  apply Derives.impI
  let H:=rowOldFit C0 a C i
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hl:=eq_trans_obj (binary_congr_right .add (lenT a) _ _ len_zero_obj) (add_zero_obj (lenT a))
  have hc:=length_strict_numeric a C (replace_le_left (unary_congr_obj .succ _ _ (weak0 hl)) (Derives.andR (Derives.andL h)))
  exact unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i (rowLoop_zero p b T a C hc))
theorem rowOld_half {n:Nat}(y p b T a C i:Term n):
    Derives [] (.imp (rowOldF (mspT y C1) p b T a C i) (rowOldF y p b T a C i)):=by
  apply Derives.impI;apply Derives.impI
  let v:=mspT y C1
  let z:=rowLoopT v p b T a C
  let next:=rowStepT z v p b T a C
  let Γ:List (Form n):=[rowOldFit y a C i,rowOldF v p b T a C i]
  have h:Derives Γ (rowOldFit y a C i):=Derives.hyp (by simp [Γ])
  have ih:Derives Γ (rowOldF v p b T a C i):=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq y C0)))
  · have he:Derives (.eq y C0::Γ) (.eq y C0):=Derives.hyp (by simp)
    have hf:=rowFit_transport y C0 a C he (wcons _ (Derives.andL h))
    have hh:=Derives.impE (weak0 (rowOld_base p b T a C i)) (Derives.andI hf (wcons _ (Derives.andR h)))
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ _ (rowLoop_congr y C0 p b T a C he))) hh
  · let Δ:List (Form n):=.not (.eq y C0)::Γ
    have hn:Derives Δ (.not (.eq y C0)):=Derives.hyp (by simp [Δ])
    have hfacts:=rowHalfFacts y p b T a C (wcons _ (Derives.andL h)) hn
    have hf:=Derives.andL hfacts
    have hz:=Derives.andL (Derives.andR hfacts)
    have hidx:=Derives.andL (Derives.andR (Derives.andR hfacts))
    have hrec:=Derives.andR (Derives.andR (Derives.andR hfacts))
    have hi:=wcons (.not (.eq y C0)) (Derives.andR h)
    have hle:=replace_le_right (eq_symm_object hidx) (weak0 (Derives.andL (addBounds_source (indexZ a) (lenT v))))
    have hlow:=Derives.impE (Derives.andL (weak0 (succ_order_obj i (indexZ z))))
      (le_trans _ _ _ (succ_le_intro _ _ (Derives.andL hi) (Derives.andR hi)) hle)
    have hb:=rowStep_old z v p b T a C i hz hlow
    have hbit:=unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i hrec)
    have hp:=Derives.impE (wcons _ ih) (Derives.andI hf hi)
    exact eq_trans_obj hbit (eq_trans_obj hb hp)
def rowOldO : OpenFormula 7 :=
  .imp (.and (.and (.not (.eq (.var 4) C0)) (.le (succT (addT (lenT (.var 4)) (lenT (.var 0)))) (lenT (.var 5))))
    (.and (.le (.var 6) (indexZ (.var 4))) (.not (.eq (.var 6) (indexZ (.var 4))))))
    (.eq (bitT (rowLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6))
      (bitT (.var 4) (.var 6)))
theorem rowOld_sub {n m:Nat}(s:Sub n m)(y p b T a C j:Term n):
    subst s (rowOldF y p b T a C j)=rowOldF (substTerm s y) (substTerm s p)
      (substTerm s b) (substTerm s T) (substTerm s a) (substTerm s C) (substTerm s j):=by
  unfold rowOldF rowOldFit rowFit rowOldGoal strictF bitT indexZ
  simp only [subst,subst_const_zero,subst_const_one,subst_succT,subst_lenT,addT,mspT,subst_binary,subst_unary]
  simp only [rowLoopT,substTerm,subst_args6]
theorem rowOld_paid:Derives [] (.all (embedOpen rowOldO)):=by
  have hE:embedOpen rowOldO=rowOldF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6):=rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction rowOldO)) ?_) ?_
  · unfold pindBase instanceOf;rw [hE,rowOld_sub]
    exact rowOld_base _ _ _ _ _ _
  · apply Derives.allI
    unfold pindParent;rw [hE,rowOld_sub]
    simpa only [substTerm,msT_eq] using rowOld_half (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem rowOld_at {n:Nat}(y p b T a C j:Term n):Derives [] (rowOldF y p b T a C j):=by
  have h:=reopen_first _ rowOld_paid
  change Derives [] (rowOldF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) at h
  have hs:=Derives.sub (Fin.cases y (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (Fin.cases C (fun _=>j))))))) h
  rw [rowOld_sub] at hs;exact hs
theorem archived_rowNew : Archived.PrintedProvable (Archived.closeAll
  (rowNewF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  exact_archived_transfer _ (rowNew_at _ _ _ _ _ _ _)
theorem archived_rowOld : Archived.PrintedProvable (Archived.closeAll
  (rowOldF (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  exact_archived_transfer _ (rowOld_at _ _ _ _ _ _ _)
#print axioms rowOld_base
#print axioms rowOld_half
#print axioms rowOld_at
#print axioms archived_rowNew
#print axioms archived_rowOld
#print axioms rowHalfFacts
#print axioms add_strict_right
#print axioms rowNew_base
#print axioms rowNew_half
#print axioms rowNew_at
end
end R2177Bits
