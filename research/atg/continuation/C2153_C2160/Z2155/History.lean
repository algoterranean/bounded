import Z2155base
namespace Z2155
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146
noncomputable section
set_option maxHeartbeats 6000000

def stateAt {n:Nat} (w pack j:Term n) : Term n := sliceT w pack j
def stateBit {n:Nat} (w pack j i:Term n) : Term n := bitT (stateAt w pack j) i

theorem subst_stateBit {n m:Nat} (s:Sub n m) (w pack j i:Term n) :
    substTerm s (stateBit w pack j i) =
      stateBit (substTerm s w) (substTerm s pack) (substTerm s j) (substTerm s i) := by
  simp only [stateBit,stateAt,bitT,mspT,subst_unary,subst_binary,subst_slice_at]

theorem stateBit_congr {n:Nat} {Γ:List (Form n)} (w pack j k i:Term n)
    (h:Derives Γ (.eq j k)) : Derives Γ (.eq (stateBit w pack j i) (stateBit w pack k i)) := by
  unfold stateBit stateAt
  have h1:=binary_congr_right .mul (lenT w) j k h
  have h2:=binary_congr_right .msp pack _ _ h1
  have h3:=binary_congr_right lowCode w _ _ h2
  exact unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i h3)

-- Fixed start row s and fixed variable i; the universal assertion is
-- maintained outside the open PIND formula.
def persistBody {n:Nat} (c w pack s i:Term n) : Form (n+1) :=
 let j:Term (n+1):=.var 0
 .imp (.and (strictF j (lenT (weaken c))) (.le (weaken s) j))
    (.eq (stateBit (weaken w) (weaken pack) (succT j) (weaken i))
         (stateBit (weaken w) (weaken pack) j (weaken i)))

def persistAll {n:Nat} (c w pack s i:Term n) : Form n :=
 .all (persistBody c w pack s i)

theorem persistAll_sub {n m:Nat} (f:Sub n m) (c w pack s i:Term n) :
    subst f (persistAll c w pack s i)=
      persistAll (substTerm f c) (substTerm f w) (substTerm f pack) (substTerm f s) (substTerm f i) := by
  simp only [persistAll,persistBody,subst,strictF,subst_stateBit,
    subst_lenT,lift_subst_weaken,subst_succT,substTerm,liftSub]
  rfl

theorem persistAll_up {n:Nat} (c w pack s i:Term n) :
    up (persistAll c w pack s i)=persistAll (weaken c) (weaken w) (weaken pack) (weaken s) (weaken i) := by
  unfold up;rw [persistAll_sub];simp only [subst_shift_weaken]

theorem persist_at {n:Nat} {Γ:List (Form n)} (c w pack s i j:Term n)
    (h:Derives Γ (persistAll c w pack s i)) :
    Derives Γ (.imp (.and (strictF j (lenT c)) (.le s j))
      (.eq (stateBit w pack (succT j) i) (stateBit w pack j i))) := by
  have hs:=Derives.allE j h
  simpa only [persistBody,instanceOf,subst,strictF,subst_lenT,
    subst_stateBit,subst_succT,substTerm,plug,subst_weaken_term] using hs

def persistInv {n:Nat} (q c w pack s i:Term n) : Form n :=
 .imp (.and (.le (lenT q) (lenT c)) (.le s (lenT q)))
    (.eq (stateBit w pack (lenT q) i) (stateBit w pack s i))

theorem persistInv_sub {n m:Nat} (f:Sub n m) (q c w pack s i:Term n) :
    subst f (persistInv q c w pack s i)=
      persistInv (substTerm f q) (substTerm f c) (substTerm f w) (substTerm f pack) (substTerm f s) (substTerm f i) := by
  simp only [persistInv,subst,subst_lenT,subst_stateBit]

theorem persist_base {n:Nat} (c w pack s i:Term n) : Derives [] (persistInv C0 c w pack s i) := by
  apply Derives.impI
  let H:Form n:=.and (.le (lenT C0) (lenT c)) (.le s (lenT C0))
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hz:Derives [H] (.eq (lenT C0) C0):=weak0 (len_zero_obj)
  have hs:=Derives.impE (weak0 (zeroLe_source s)) (replace_le_right hz (Derives.andR h))
  exact stateBit_congr w pack (lenT C0) s i (eq_trans_obj hz (eq_symm_object hs))

theorem persist_half {n:Nat} (q c w pack s i:Term n) :
    Derives [persistAll c w pack s i]
      (.imp (persistInv (mspT q C1) c w pack s i) (persistInv q c w pack s i)) := by
  apply Derives.impI;apply Derives.impI
  let p:=mspT q C1
  let H:=persistAll c w pack s i
  let L:Form n:=.and (.le (lenT q) (lenT c)) (.le s (lenT q))
  let I:=persistInv p c w pack s i
  let Γ:List (Form n):=[L,I,H]
  have h:Derives Γ L:=Derives.hyp (by simp [Γ])
  have ih:Derives Γ I:=Derives.hyp (by simp [Γ])
  have hall:Derives Γ H:=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have hz:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
    have hlen:=eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 (len_zero_obj))
    have hs:=Derives.impE (weak0 (zeroLe_source s)) (replace_le_right hlen (wcons _ (Derives.andR h)))
    exact stateBit_congr w pack (lenT q) s i (eq_trans_obj hlen (eq_symm_object hs))
  · let Δ:=.not (.eq q C0)::Γ
    have hn:Derives Δ (.not (.eq q C0)):=Derives.hyp (by simp [Δ])
    have hl:Derives Δ (.eq (lenT q) (succT (lenT p))) :=
      Derives.impE (weak0 (len_half_obj q)) hn
    have hpaid:=replace_le_left hl (wcons _ (Derives.andL h))
    have hp:=succ_le_lower (lenT p) (lenT c) hpaid
    have hstrict:Derives Δ (strictF (lenT p) (lenT c)):=
      Derives.andI hp (succ_le_neq _ _ hpaid)
    have hs:=replace_le_right hl (wcons _ (Derives.andR h))
    have hsplit:=Derives.impE (weak0 (discrete_source s (lenT p))) hs
    apply Derives.orE hsplit
    · have hsp:Derives (.le s (lenT p)::Δ) (.le s (lenT p)):=Derives.hyp (by simp)
      have hprev:=Derives.impE (wcons _ (wcons _ ih)) (Derives.andI (wcons _ hp) hsp)
      have hstep:=Derives.impE (persist_at c w pack s i (lenT p) (wcons _ (wcons _ hall)))
        (Derives.andI (wcons _ hstrict) hsp)
      exact eq_trans_obj (stateBit_congr w pack _ _ i (wcons _ hl)) (eq_trans_obj hstep hprev)
    · have hse:Derives (.eq s (succT (lenT p))::Δ) (.eq s (succT (lenT p))):=Derives.hyp (by simp)
      exact stateBit_congr w pack _ _ i (eq_trans_obj (wcons _ hl) (eq_symm_object hse))

def persistOpen : OpenFormula 6 :=
 .imp (.and (.le (lenT (.var 0)) (lenT (.var 1))) (.le (.var 4) (lenT (.var 0))))
    (.eq (stateBit (.var 2) (.var 3) (lenT (.var 0)) (.var 5))
         (stateBit (.var 2) (.var 3) (.var 4) (.var 5)))

theorem persist_paid : Derives [persistAll (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)]
    (.all (embedOpen persistOpen)) := by
  let H:=persistAll (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)
  have hE:embedOpen persistOpen=persistInv (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5):=rfl
  have hb:Derives [H] (pindBase persistOpen):=by
    unfold pindBase instanceOf
    rw [hE,persistInv_sub]
    exact weak0 (persist_base (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4))
  have hs:Derives [H] (.all (.imp (pindParent persistOpen) (embedOpen persistOpen))) := by
    apply Derives.allI
    change Derives [up H] _
    unfold H
    rw [persistAll_up]
    unfold pindParent
    rw [hE,persistInv_sub]
    simpa only [substTerm,msT_eq] using persist_half (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  exact Derives.impE (Derives.impE (Derives.ax (Ax.induction persistOpen)) hb) hs

def persistSub {n:Nat} (c w pack s i:Term n) : Sub 5 n :=
 Fin.cases c (Fin.cases w (Fin.cases pack (Fin.cases s (fun _=>i))))

theorem persist_final {n:Nat} (c w pack s i:Term n) :
    Derives [] (.imp (.and (persistAll c w pack s i) (.le s (lenT c)))
      (.eq (stateBit w pack (lenT c) i) (stateBit w pack s i))) := by
  apply Derives.impI
  let H:Form n:=.and (persistAll c w pack s i) (.le s (lenT c))
  have hh:Derives [H] H:=Derives.hyp (by simp)
  have h:=Derives.sub (persistSub c w pack s i) persist_paid
  have hH:subst (persistSub c w pack s i) (persistAll (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4))=persistAll c w pack s i:=by
    rw [persistAll_sub];rfl
  have hB:subst (persistSub c w pack s i) (.all (embedOpen persistOpen))=
    .all (persistInv (.var 0) (weaken c) (weaken w) (weaken pack) (weaken s) (weaken i)) := by
    change subst _ (.all (persistInv (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))=_
    simp only [subst,persistInv_sub];rfl
  rw [List.map_cons,List.map_nil,hH,hB] at h
  have hI:=Derives.allE c h
  have hI':Derives [persistAll c w pack s i] (persistInv c c w pack s i):=by
    simpa only [instanceOf,persistInv_sub,substTerm,plug,subst_weaken_term] using hI
  exact Derives.impE (Derives.impE (weak0 (Derives.impI hI')) (Derives.andL hh)) (Derives.andI (weak0 (refl_source _)) (Derives.andR hh))

theorem persist_shift {n:Nat} (c w pack s t i:Term n) :
 Derives [] (.imp (.and (persistAll c w pack s i) (.le s t)) (persistAll c w pack t i)) := by
 apply Derives.impI;apply Derives.allI;apply Derives.impI
 let H:Form n:=.and (persistAll c w pack s i) (.le s t)
 let j:Term (n+1):=.var 0
 let L:Form (n+1):=.and (strictF j (lenT (weaken c))) (.le (weaken t) j)
 let Γ:List (Form (n+1)):=[L,up H]
 have hh:Derives Γ (up H):=Derives.hyp (by simp [Γ])
 have h:Derives Γ (.and (persistAll (weaken c) (weaken w) (weaken pack) (weaken s) (weaken i))
    (.le (weaken s) (weaken t))) := by
   unfold H up at hh
   simp only [subst,persistAll_sub,subst_shift_weaken] at hh
   exact hh
 have hl:Derives Γ L:=Derives.hyp (by simp [Γ])
 have hst:=trans_apply orderTrans_source _ _ _ (Derives.andR h) (Derives.andR hl)
 exact Derives.impE (persist_at (weaken c) (weaken w) (weaken pack) (weaken s) (weaken i) j (Derives.andL h))
   (Derives.andI (Derives.andL hl) hst)

def birthAll {n:Nat} (c w pack bw births:Term n) : Form n :=
 .all (persistAll (weaken c) (weaken w) (weaken pack)
   (sliceT (weaken bw) (weaken births) (.var 0)) (.var 0))

theorem birth_at {n:Nat} {Γ:List (Form n)} (c w pack bw births i:Term n)
    (h:Derives Γ (birthAll c w pack bw births)) :
    Derives Γ (persistAll c w pack (sliceT bw births i) i) := by
  have hs:=Derives.allE i h
  simpa only [birthAll,instanceOf,persistAll_sub,subst_slice_at,substTerm,plug,subst_weaken_term] using hs

theorem birth_preserves_after {n:Nat} (c w pack bw births s i:Term n) :
    Derives [] (.imp (.and (birthAll c w pack bw births) (.le (sliceT bw births i) s))
      (persistAll c w pack s i)) := by
  apply Derives.impI
  let H:Form n:=.and (birthAll c w pack bw births) (.le (sliceT bw births i) s)
  have h:Derives [H] H:=Derives.hyp (by simp)
  exact Derives.impE (weak0 (persist_shift c w pack (sliceT bw births i) s i))
    (Derives.andI (birth_at c w pack bw births i (Derives.andL h)) (Derives.andR h))

#print axioms persist_shift
#print axioms birth_at
#print axioms birth_preserves_after
#print axioms subst_stateBit
#print axioms stateBit_congr
#print axioms persistAll_sub
#print axioms persistAll_up
#print axioms persist_at
#print axioms persistInv_sub
#print axioms persist_base
#print axioms persist_half
#print axioms persist_paid
#print axioms persist_final
end
end Z2155
