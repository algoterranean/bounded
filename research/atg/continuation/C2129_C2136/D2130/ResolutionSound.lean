namespace D2130
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122
noncomputable section
set_option maxHeartbeats 4000000

def zeroPersistF {n : Nat} (a k j : Term n) : Form n :=
  .imp (.and (.le k j) (.eq (mspT a k) C0)) (.eq (mspT a j) C0)
def zeroPersistO : OpenFormula 3 :=
  .imp (.and (.le (.var 2) (.var 0)) (.eq (mspT (.var 1) (.var 2)) C0))
       (.eq (mspT (.var 1) (.var 0)) C0)

theorem zeroPersistO_base : BaseOpen zeroPersistO := by
  have h (i : Fin 3) : BaseTerm (mspT (.var 1 : Term 3) (.var i)) := by
    apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact BaseTerm.var _
    · exact BaseTerm.var _
  exact BaseOpen.imp (BaseOpen.and (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.eq (h 2) (BaseTerm.zero _))) (BaseOpen.eq (h 0) (BaseTerm.zero _))

theorem zeroPersist_base {n : Nat} (a k : Term n) : Derives [] (zeroPersistF a k C0) := by
  apply Derives.impI
  have h : Derives [.and (.le k C0) (.eq (mspT a k) C0)] (.and (.le k C0) (.eq (mspT a k) C0)) := Derives.hyp (by simp)
  have hk := Derives.impE (weak0 (zeroLe_source k)) (Derives.andL h)
  exact eq_trans_obj (eq_symm_object (binary_congr_right .msp a k C0 hk)) (Derives.andR h)

theorem zeroPersist_step {n : Nat} (a k j : Term n) :
    Derives [] (.imp (zeroPersistF a k j) (zeroPersistF a k (succT j))) := by
  apply Derives.impI; apply Derives.impI
  let head : Form n := .and (.le k (succT j)) (.eq (mspT a k) C0)
  let Γ : List (Form n) := [head,zeroPersistF a k j]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hi : Derives Γ (zeroPersistF a k j) := Derives.hyp (by simp [Γ])
  have hs := Derives.impE (weak0 (discrete_source k j)) (Derives.andL h)
  apply Derives.orE hs
  · have he : Derives (.le k j::Γ) (.le k j) := Derives.hyp (by simp)
    exact msp_zero_next_general a j (Derives.impE (wcons _ hi) (Derives.andI he (wcons _ (Derives.andR h))))
  · have he : Derives (.eq k (succT j)::Γ) (.eq k (succT j)) := Derives.hyp (by simp)
    exact eq_trans_obj (binary_congr_right .msp a _ _ (eq_symm_object he)) (wcons _ (Derives.andR h))

theorem zeroPersist_closed : Derives [] (.all (embedOpen zeroPersistO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction zeroPersistO zeroPersistO_base)) ?_) ?_
  · simpa only [pindBase,zeroPersistO,zeroPersistF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,substTerm,plug,mspT] using zeroPersist_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [zeroPersistO,zeroPersistF,embedOpen,sindStep,subst,subst_binary,subst_const_zero,substTerm,mspT] using zeroPersist_step (.var 1 : Term 3) (.var 2) (.var 0)

theorem zeroPersist_at {n : Nat} (a k j : Term n) : Derives [] (zeroPersistF a k j) := by
  have hh : Derives [] (embedOpen zeroPersistO) := reopen_first _ zeroPersist_closed
  let s : Sub 3 n := Fin.cases j (Fin.cases a (fun _=>k))
  have h0 : s 0=j := rfl
  have h1 : s 1=a := rfl
  have h2 : s 2=k := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,zeroPersistO,zeroPersistF,embedOpen,subst,subst_binary,subst_const_zero,substTerm,mspT,h0,h1,h2] using hs

theorem bit_dominated_index {n : Nat} {Γ : List (Form n)} (a q i : Term n)
    (ha : Derives Γ (.le a q)) (h : Derives Γ (.eq (bitT a i) C1)) : Derives Γ (strictF i (lenT q)) := by
  have hz := saturation_dominance a q ha
  have hn : Derives Γ (.not (.le (lenT q) i)) := by
    apply Derives.notI
    have hle : Derives (.le (lenT q) i::Γ) (.le (lenT q) i) := Derives.hyp (by simp)
    have hm := Derives.impE (weak0 (zeroPersist_at a (lenT q) i)) (Derives.andI hle (wcons _ hz))
    have hb := eq_trans_obj (unary_congr_obj bit0Code _ _ hm) (weak0 bit_zero_ground_at)
    exact zero_one_false (eq_trans_obj (eq_symm_object hb) (wcons _ h))
  have hs : Derives Γ (totalF i (lenT q)) := weak0 (total_source i (lenT q))
  apply Derives.orE hs
  · apply Derives.andI (Derives.hyp (by simp))
    apply Derives.notI
    have he : Derives (.eq i (lenT q)::.le i (lenT q)::Γ) (.eq i (lenT q)) := Derives.hyp (by simp)
    exact Derives.notE (wcons _ (wcons _ hn)) (replace_le_right (eq_symm_object he) (weak0 (refl_source (lenT q))))
  · exact Derives.falseE (Derives.notE (wcons _ hn) (Derives.hyp (by simp)))

def resClock {n : Nat} (a b result : Term n) : Term n := succT (addT (addT a b) result)

theorem resClock_domA {n : Nat} (a b result : Term n) : Derives [] (.le a (resClock a b result)) := by
  have h1 := Derives.andL (addBounds_source a b)
  have h2 := Derives.andL (addBounds_source (addT a b) result)
  have h3 := trans_apply orderTrans_source a (addT a b) (addT (addT a b) result) h1 h2
  exact mono_apply a _ h3

theorem resClock_domB {n : Nat} (a b result : Term n) : Derives [] (.le b (resClock a b result)) := by
  have h1 := Derives.andR (addBounds_source a b)
  have h2 := Derives.andL (addBounds_source (addT a b) result)
  have h3 := trans_apply orderTrans_source b (addT a b) (addT (addT a b) result) h1 h2
  exact mono_apply b _ h3

theorem resClock_domR {n : Nat} (a b result : Term n) : Derives [] (.le result (resClock a b result)) :=
  mono_apply result _ (Derives.andR (addBounds_source (addT a b) result))

-- Exact original resScan arity-five application/arity-six step.
def resSub {n : Nat} (q a b result pivot : Term n) : Sub 5 n :=
  Fin.cases q (Fin.cases a (Fin.cases b (Fin.cases result (fun _=>pivot))))

theorem res_args_Y {n : Nat} (q a b result pivot : Term n) (t : Term 5) :
    substTerm (resSub q a b result pivot) (appY resScan t) =
      resScanT (substTerm (resSub q a b result pivot) t) a b result pivot := by
  unfold appY resScanT
  change Term.app resScan _ = Term.app resScan _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ k=>cases k using Fin.cases with
    | zero=>rfl
    | succ l=>cases l using Fin.cases with
      | zero=>rfl
      | succ m=>cases m using Fin.cases <;> rfl

theorem res_args_step {n : Nat} (q a b result pivot : Term n) (t u : Term 5) :
    substTerm (resSub q a b result pivot) (appStep resStep t u) =
      resStepT (substTerm (resSub q a b result pivot) t)
        (substTerm (resSub q a b result pivot) u) a b result pivot := by
  unfold appStep resStepT
  change Term.app resStep _ = Term.app resStep _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ k=>cases k using Fin.cases with
    | zero=>rfl
    | succ l=>cases l using Fin.cases with
      | zero=>rfl
      | succ m=>cases m using Fin.cases with
        | zero=>rfl
        | succ z=>cases z using Fin.cases <;> rfl

theorem res_scan_bool_at {n : Nat} (q a b result pivot : Term n) :
    Derives [] (boolForm (resScanT q a b result pivot)) := by
  let s := resSub q a b result pivot
  have h0 : s 0=q := rfl
  have hs := Derives.sub s res_scan_bool
  simpa only [List.map_nil,boolForm,subst,res_args_Y,subst_const_zero,subst_const_one,substTerm,h0,s] using hs

theorem res_even_at {n : Nat} (p a b result pivot : Term n) : Derives []
    (.imp (.not (.eq p C0))
      (.eq (resScanT (mul two p) a b result pivot) (resStepT (resScanT p a b result pivot) p a b result pivot))) := by
  let s := resSub p a b result pivot
  have h0 : s 0=p := rfl
  have hs := Derives.sub s (exact_even_rec resStep res_step_boolean)
  have he : scanC resStep=resScan := rfl
  rw [he] at hs
  simpa only [List.map_nil,subst,res_args_Y,res_args_step,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem res_odd_at {n : Nat} (p a b result pivot : Term n) : Derives []
    (.eq (resScanT (succ (mul two p)) a b result pivot)
      (resStepT (resScanT p a b result pivot) p a b result pivot)) := by
  let s := resSub p a b result pivot
  have h0 : s 0=p := rfl
  have hsuc (u : Term 5) : substTerm s (succ u) = succ (substTerm s u) := rfl
  have hs := Derives.sub s (exact_odd_rec resStep res_step_boolean)
  have he : scanC resStep=resScan := rfl
  rw [he] at hs
  simpa only [List.map_nil,subst,res_args_Y,res_args_step,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

theorem res_scan_congr {n : Nat} {Γ : List (Form n)} (p q a b result pivot : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (resScanT p a b result pivot) (resScanT q a b result pivot)) := by
  let P : Form (n+1) := .eq (weaken (resScanT p a b result pivot))
      (resScanT (.var 0) (weaken a) (weaken b) (weaken result) (weaken pivot))
  have hp (t : Term n) : instanceOf P t = .eq (resScanT p a b result pivot) (resScanT t a b result pivot) := by
    unfold P instanceOf subst
    rw [subst_weaken_term]
    congr 1
    unfold resScanT
    change Term.app resScan _ = Term.app resScan _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ k=>cases k using Fin.cases with
      | zero=>exact subst_weaken_term t a
      | succ l=>cases l using Fin.cases with
        | zero=>exact subst_weaken_term t b
        | succ m=>cases m using Fin.cases with
          | zero=>exact subst_weaken_term t result
          | succ z=>exact subst_weaken_term t pivot
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

theorem res_half_at {n : Nat} {Γ : List (Form n)} (q a b result pivot : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (resScanT q a b result pivot)
      (resStepT (resScanT (ms q one) a b result pivot) (ms q one) a b result pivot)) := by
  let p := ms q one
  let even := mul two p; let odd := succ even
  have hv : Derives Γ (.or (.eq q even) (.eq q odd)) := by simpa only [msT_eq,mulT_eq] using (weak0 (parity_obj q) : Derives Γ _)
  apply Derives.orE hv
  · have he : Derives (.eq q even::Γ) (.eq q even) := Derives.hyp (by simp)
    have hne : Derives (.eq q even::Γ) (.not (.eq p C0)) := by
      apply Derives.notI
      have ht : Derives (.eq p C0::.eq q even::Γ) (.eq p C0) := Derives.hyp (by simp)
      have hc : Derives (.eq p C0::.eq q even::Γ) (.eq (mulT C2 p) (mulT C2 C0)) := binary_congr_right .mul C2 p C0 ht
      have h2 : Derives (.eq p C0::.eq q even::Γ) (.eq even (mul two z)) := by simpa only [mulT_eq] using hc
      have h3 : Derives (.eq p C0::.eq q even::Γ) (.eq (mul two z) z) := by
        simpa only [mulT_eq] using (weak0 (mul_zero_obj (C2:Term n)) : Derives (.eq p C0::.eq q even::Γ) _)
      exact Derives.notE (wcons _ (wcons _ hn)) (eq_trans_obj (wcons _ he) (eq_trans_obj h2 h3))
    exact eq_trans_obj (res_scan_congr _ _ _ _ _ _ he) (Derives.impE (weak0 (res_even_at p a b result pivot)) hne)
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    exact eq_trans_obj (res_scan_congr _ _ _ _ _ _ he) (weak0 (res_odd_at p a b result pivot))

theorem res_half_decode {n : Nat} {Γ : List (Form n)} (q a b result pivot : Term n)
    (hn : Derives Γ (.not (.eq q C0))) (h : Derives Γ (.eq (resScanT q a b result pivot) C1)) :
    Derives Γ (.and (.eq (resScanT (ms q one) a b result pivot) C1)
      (.eq (resLiteralAt (lenT (ms q one)) a b result pivot) C1)) := by
  let p := ms q one
  have he := eq_trans_obj (eq_symm_object (res_half_at q a b result pivot hn)) h
  exact resStep_decode (resScanT p a b result pivot) p a b result pivot (weak0 (res_scan_bool_at _ _ _ _ _)) he

theorem subst_resLiteral {n m : Nat} (s : Sub n m) (i a b result pivot : Term n) :
    substTerm s (resLiteralAt i a b result pivot) = resLiteralAt (substTerm s i) (substTerm s a)
      (substTerm s b) (substTerm s result) (substTerm s pivot) := by
  unfold resLiteralAt resExpectedAt resLeftAt resRightAt eqBitT bitT negT xorT orT addT mulT succT mspT flipT ATG.G2036.eqT
  simp only [xorT,addT,mulT,mspT,negT,succT,subst_succT,subst_binary,subst_unary,subst_const_one,subst_c2]

theorem resLiteral_congr {n : Nat} {Γ : List (Form n)} (i j a b result pivot : Term n)
    (he : Derives Γ (.eq i j)) :
    Derives Γ (.eq (resLiteralAt i a b result pivot) (resLiteralAt j a b result pivot)) := by
  let P : Form (n+1) := .eq (weaken (resLiteralAt i a b result pivot))
    (resLiteralAt (.var 0) (weaken a) (weaken b) (weaken result) (weaken pivot))
  have hp (t : Term n) : instanceOf P t = .eq (resLiteralAt i a b result pivot) (resLiteralAt t a b result pivot) := by
    unfold P instanceOf subst
    rw [subst_weaken_term,subst_resLiteral]
    simp only [subst_weaken_term,substTerm,plug]; rfl
  rw [←hp j]; apply Derives.eqReplace P i j he
  rw [hp i]; exact Derives.eqRefl _

-- All paid literal addresses in the *actual resScan* are checked.
def resPaidF {n : Nat} (q i a b result pivot : Term n) : Form n :=
  .imp (.and (.eq (resScanT q a b result pivot) C1) (strictF i (lenT q)))
    (.eq (resLiteralAt i a b result pivot) C1)

theorem resPaid_base {n : Nat} (i a b result pivot : Term n) :
    Derives [] (resPaidF C0 i a b result pivot) := by
  apply Derives.impI
  have h : Derives [.and (.eq (resScanT C0 a b result pivot) C1) (strictF i (lenT C0))]
      (.and (.eq (resScanT C0 a b result pivot) C1) (strictF i (lenT C0))) := Derives.hyp (by simp)
  have hl := replace_le_right (weak0 len_zero_obj) (Derives.andL (Derives.andR h))
  have he := Derives.impE (weak0 (zeroLe_source i)) hl
  exact Derives.falseE (Derives.notE (Derives.andR (Derives.andR h)) (eq_trans_obj he (eq_symm_object (weak0 len_zero_obj))))

theorem resPaid_half {n : Nat} (q i a b result pivot : Term n) :
    Derives [] (.imp (resPaidF (ms q one) i a b result pivot) (resPaidF q i a b result pivot)) := by
  apply Derives.impI; apply Derives.impI
  let p := ms q one
  let head : Form n := .and (.eq (resScanT q a b result pivot) C1) (strictF i (lenT q))
  let Γ : List (Form n) := [head,resPaidF p i a b result pivot]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hi : Derives Γ (resPaidF p i a b result pivot) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hz := unary_congr_obj .len _ _ he
    have hh : Derives (.eq q C0::Γ) (strictF i (lenT C0)) :=
      strict_transport _ _ _ _ (Derives.eqRefl _) hz (wcons _ (Derives.andR h))
    have hs := eq_trans_obj (eq_symm_object (res_scan_congr q C0 a b result pivot he)) (wcons _ (Derives.andL h))
    exact Derives.impE (weak0 (resPaid_base i a b result pivot)) (Derives.andI hs hh)
  · let Δ : List (Form n) := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hd := res_half_decode q a b result pivot hn (wcons _ (Derives.andL h))
    have hl : Derives Δ (.eq (lenT q) (succT (lenT p))) := by
      simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
    have hh : Derives Δ (strictF i (succT (lenT p))) :=
      strict_transport _ _ _ _ (Derives.eqRefl _) hl (wcons _ (Derives.andR h))
    have hs := primitive_strict_succ i (lenT p) hh
    apply Derives.orE hs
    · have ht : Derives (strictF i (lenT p)::Δ) (strictF i (lenT p)) := Derives.hyp (by simp)
      exact Derives.impE (wcons _ (wcons _ hi)) (Derives.andI (wcons _ (Derives.andL hd)) ht)
    · have he : Derives (.eq i (lenT p)::Δ) (.eq i (lenT p)) := Derives.hyp (by simp)
      exact eq_trans_obj (resLiteral_congr i (lenT p) a b result pivot he) (wcons _ (Derives.andR hd))

-- Actual resScanTerm substitutions, needed by open PIND and specialization.
theorem subst_resScan {n m : Nat} (s : Sub n m) (q a b result pivot : Term n) :
    substTerm s (resScanT q a b result pivot) =
      resScanT (substTerm s q) (substTerm s a) (substTerm s b) (substTerm s result) (substTerm s pivot) := by
  unfold resScanT
  change Term.app resScan _ = Term.app resScan _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ k=>cases k using Fin.cases with
    | zero=>rfl
    | succ l=>cases l using Fin.cases with
      | zero=>rfl
      | succ m=>cases m using Fin.cases <;> rfl

def resPaidO : OpenFormula 6 :=
  .imp (.and (.eq (resScanT (.var 0) (.var 2) (.var 3) (.var 4) (.var 5)) C1)
             (strictOpen (.var 1) (lenT (.var 0))))
       (.eq (resLiteralAt (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) C1)

theorem resPaid_pind_base : Derives [] (pindBase resPaidO) := by
  have hh := resPaid_base (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4)
  simpa only [pindBase,resPaidO,resPaidF,strictOpen,strictF,embedOpen,instanceOf,subst,
    subst_resScan,subst_resLiteral,subst_lenT,subst_const_one,substTerm,plug] using hh

theorem resPaid_pind_step : Derives [] (.all (.imp (pindParent resPaidO) (embedOpen resPaidO))) := by
  apply Derives.allI
  have he : pindParent resPaidO = resPaidF (ms (.var 0) one) (.var 1 : Term 6) (.var 2) (.var 3) (.var 4) (.var 5) := by
    unfold pindParent resPaidO resPaidF strictOpen strictF
    simp only [embedOpen,subst,subst_resScan,subst_resLiteral,subst_lenT,subst_const_one,substTerm]; rfl
  rw [he]; exact resPaid_half (.var 0 : Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

theorem all_paid_resolution : Derives [] (.all (embedOpen resPaidO)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction resPaidO)) resPaid_pind_base) resPaid_pind_step

theorem paid_resolution_at {n : Nat} (q i a b result pivot : Term n) : Derives [] (resPaidF q i a b result pivot) := by
  have hh : Derives [] (embedOpen resPaidO) := reopen_first _ all_paid_resolution
  let s : Sub 6 n := Fin.cases q (Fin.cases i (Fin.cases a (Fin.cases b (Fin.cases result (fun _=>pivot)))))
  have h0 : s 0=q := rfl
  have h1 : s 1=i := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=b := rfl
  have h4 : s 4=result := rfl
  have h5 : s 5=pivot := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,resPaidO,resPaidF,strictOpen,strictF,embedOpen,subst,subst_resScan,subst_resLiteral,
    subst_lenT,subst_const_one,substTerm,h0,h1,h2,h3,h4,h5] using hs

theorem resCode_expand {n : Nat} (a b r p : Term n) :
    Derives [] (.eq (quaternary resCode a b r p) (mulT (mulT (bitT a p) (bitT b (flipT p))) (resScanT (resClock a b r) a b r p))) := by
  let t := mulT (mulT (bitT (.var 0 : Term 4) (.var 3)) (bitT (.var 1) (flipT (.var 3))))
       (resScanT (succT (addT (addT (.var 0) (.var 1)) (.var 2))) (.var 0) (.var 1) (.var 2) (.var 3))
  let s : Sub 4 n := Fin.cases a (Fin.cases b (Fin.cases r (fun _=>p)))
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have h2 : s 2=r := rfl
  have h3 : s 3=p := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  let clock := succT (addT (addT a b) r)
  let body := mulT (mulT (bitT a p) (bitT b (flipT p))) (resScanT clock a b r p)
  have hscan4 : substTerm s (resScanT (succT (addT (addT (.var 0 : Term 4) (.var 1)) (.var 2))) (.var 0) (.var 1) (.var 2) (.var 3)) = resScanT clock a b r p := by
    unfold resScanT
    change Term.app resScan _ = Term.app resScan _
    congr; funext j; cases j using Fin.cases with
    | zero=>
      change substTerm s (succT (addT (addT (.var 0 : Term 4) (.var 1)) (.var 2))) = clock
      simp only [clock,subst_succT,addT,subst_binary,substTerm,h0,h1,h2]
    | succ k=>cases k using Fin.cases with
      | zero=>rfl
      | succ l=>cases l using Fin.cases with
        | zero=>rfl
        | succ m=>cases m using Fin.cases <;> rfl
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,subst,termAxiom,embedOpen,subst_app_vars] using ht
  have hbody : substTerm s t=body := by
    unfold t body
    simp only [mulT,subst_binary,hscan4]
    simp only [mulT,bitT,flipT,negT,addT,mspT,succT,subst_binary,subst_unary,subst_succT,subst_const_one,subst_c2,substTerm,h0,h1,h2,h3,hscan4]
  rw [hbody] at hform
  have he : Derives [] (.eq (quaternary resCode a b r p) body) := hform
  exact he

theorem resCode_components {n : Nat} {Γ : List (Form n)} (a b result pivot : Term n)
    (h : Derives Γ (.eq (quaternary resCode a b result pivot) C1)) :
    Derives Γ (.and (.and (.eq (bitT a pivot) C1) (.eq (bitT b (flipT pivot)) C1))
      (.eq (resScanT (resClock a b result) a b result pivot) C1)) := by
  let hA : Derives Γ (boolForm (bitT a pivot)) := weak0 (bit_boolean _)
  let hB : Derives Γ (boolForm (bitT b (flipT pivot))) := weak0 (bit_boolean _)
  let hR : Derives Γ (boolForm (resScanT (resClock a b result) a b result pivot)) := weak0 (res_scan_bool_at _ _ _ _ _)
  have he := eq_trans_obj (eq_symm_object (weak0 (resCode_expand a b result pivot))) h
  have ht := bool_product_one _ _ (bool_mul_obj _ _ hA hB) hR he
  exact Derives.andI (bool_product_one _ _ hA hB (Derives.andL ht)) (Derives.andR ht)

theorem literalMatchAt_congr {n : Nat} {Γ : List (Form n)} (i j assignment : Term n)
    (h : Derives Γ (.eq i j)) : Derives Γ (.eq (literalMatchAt i assignment) (literalMatchAt j assignment)) := by
  have hm := unary_congr_obj bit0Code i j h
  have hq := binary_congr_left .msp i j C1 h
  have hs := unary_congr_obj bit0Code _ _ (binary_congr_right .msp assignment (mspT i C1) (mspT j C1) hq)
  exact eqBit_congr_source _ _ _ _ hm hs

theorem literal_bit_of_sat {n : Nat} {Γ : List (Form n)} (i a assignment : Term n)
    (h : Derives Γ (.eq (satLiteralAt i a assignment) C1)) : Derives Γ (.eq (bitT a i) C1) :=
  Derives.andL (bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) h)

theorem literal_match_of_sat {n : Nat} {Γ : List (Form n)} (i a assignment : Term n)
    (h : Derives Γ (.eq (satLiteralAt i a assignment) C1)) : Derives Γ (.eq (literalMatchAt i assignment) C1) :=
  Derives.andR (bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) h)

theorem literal_to_satCode {n : Nat} {Γ : List (Form n)} (i a assignment : Term n)
    (h : Derives Γ (.eq (satLiteralAt i a assignment) C1)) : Derives Γ (.eq (binary satCode a assignment) C1) := by
  have hi := bit_positive_index a i (literal_bit_of_sat i a assignment h)
  have hh := Derives.impE (weak0 (litAccept_at a i a assignment)) (Derives.andI hi h)
  exact eq_trans_obj (weak0 (satCode_expand a assignment)) hh

theorem satCode_extract {n : Nat} {Γ : List (Form n)} (a assignment : Term n)
    (h : Derives Γ (.eq (binary satCode a assignment) C1)) :
    Derives Γ (.eq (satLiteralAt (witScanT a a assignment) a assignment) C1) := by
  have hs := eq_trans_obj (eq_symm_object (weak0 (satCode_expand a assignment))) h
  exact Derives.andR (Derives.impE (weak0 (paid_witness_at a a assignment)) hs)

-- The two accepting parent witness indices are extracted constructively.
-- If neither survives, both removed complementary pivots would match the
-- same assignment; this is impossible by the actual flipT relation.
def resolutionCodeF {n : Nat} (a b result pivot assignment : Term n) : Form n :=
  .imp (.and (.eq (quaternary resCode a b result pivot) C1)
             (.and (.eq (binary satCode a assignment) C1) (.eq (binary satCode b assignment) C1)))
       (.eq (binary satCode result assignment) C1)

theorem resolutionCode_source {n : Nat} (a b result pivot assignment : Term n) :
    Derives [] (resolutionCodeF a b result pivot assignment) := by
  apply Derives.impI
  let head : Form n := .and (.eq (quaternary resCode a b result pivot) C1)
             (.and (.eq (binary satCode a assignment) C1) (.eq (binary satCode b assignment) C1))
  let Γ : List (Form n) := [head]
  let i := witScanT a a assignment
  let j := witScanT b b assignment
  let q := resClock a b result
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hscan := Derives.andR (resCode_components a b result pivot (Derives.andL h))
  have hA : Derives Γ (.eq (satLiteralAt i a assignment) C1) := satCode_extract a assignment (Derives.andL (Derives.andR h))
  have hB : Derives Γ (.eq (satLiteralAt j b assignment) C1) := satCode_extract b assignment (Derives.andR (Derives.andR h))
  have hi := bit_dominated_index a q i (weak0 (resClock_domA a b result)) (literal_bit_of_sat i a assignment hA)
  have hj := bit_dominated_index b q j (weak0 (resClock_domB a b result)) (literal_bit_of_sat j b assignment hB)
  have hRi := Derives.impE (weak0 (paid_resolution_at q i a b result pivot)) (Derives.andI hscan hi)
  have hRj := Derives.impE (weak0 (paid_resolution_at q j a b result pivot)) (Derives.andI hscan hj)
  apply Derives.orE (weak0 (em_obj (.eq i pivot)))
  · let Δ : List (Form n) := .eq i pivot::Γ
    have ei : Derives Δ (.eq i pivot) := Derives.hyp (by simp [Δ])
    apply Derives.orE (weak0 (em_obj (.eq j (flipT pivot))))
    · let E : List (Form n) := .eq j (flipT pivot)::Δ
      have ej : Derives E (.eq j (flipT pivot)) := Derives.hyp (by simp [E])
      have hmi : Derives E (.eq (literalMatchAt i assignment) C1) := literal_match_of_sat i a assignment (wcons _ (wcons _ hA))
      have hmj : Derives E (.eq (literalMatchAt j assignment) C1) := literal_match_of_sat j b assignment (wcons _ (wcons _ hB))
      have ha' := eq_trans_obj (eq_symm_object (literalMatchAt_congr i pivot assignment (wcons _ ei))) hmi
      have hb' := eq_trans_obj (eq_symm_object (literalMatchAt_congr j (flipT pivot) assignment ej)) hmj
      exact Derives.falseE (pivot_collision_source pivot assignment ha' hb')
    · have ej : Derives (.not (.eq j (flipT pivot))::Δ) (.not (.eq j (flipT pivot))) := Derives.hyp (by simp)
      exact literal_to_satCode j result assignment
        (res_survive_right j a b result pivot assignment (wcons _ (wcons _ hRj)) (wcons _ (wcons _ hB)) ej)
  · have ei : Derives (.not (.eq i pivot)::Γ) (.not (.eq i pivot)) := Derives.hyp (by simp)
    exact literal_to_satCode i result assignment
      (res_survive_left i a b result pivot assignment (wcons _ hRi) (wcons _ hA) ei)

theorem archived_resolutionCode (a b result pivot assignment : Term 5) :
    Archived.PrintedProvable (Archived.closeAll (resolutionCodeF a b result pivot assignment)) :=
  exact_archived_transfer _ (resolutionCode_source a b result pivot assignment)

-- Explicit native row induction step. Keep all seven actual receipt
-- variables and add an independent eighth assignment variable.
def rowLift : Sub 7 8 := fun j=>.var j.castSucc
def rowLiftTerm (t : Term 7) : Term 8 := substTerm rowLift t
def A8 : Term 8 := .var 7
def sat1F {n : Nat} (t assignment : Term n) : Form n := .eq (binary satCode t assignment) C1
def rowPass8 : Form 8 :=
  subst rowLift (.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar)))
def priorSat8 : Form 8 :=
  .and (.imp (strictF (rowLiftTerm rowX) (lenT (rowLiftTerm rowBC))) (sat1F (rowLiftTerm rowPremise) A8))
    (.and (.imp (strictF (rowLiftTerm rowX) (rowLiftTerm rowI)) (sat1F (rowLiftTerm rowU) A8))
          (.imp (strictF (rowLiftTerm rowY) (rowLiftTerm rowI)) (sat1F (rowLiftTerm rowV) A8)))
def inputRule8 : Form 8 :=
  .and (.eq (rowLiftTerm rowTag) C0)
    (.and (strictF (rowLiftTerm rowX) (lenT (rowLiftTerm rowBC)))
          (.eq (rowLiftTerm rowResult) (rowLiftTerm rowPremise)))
def resRule8 : Form 8 :=
  .and (.eq (rowLiftTerm rowTag) C1)
    (.and (.and (strictF (rowLiftTerm rowX) (rowLiftTerm rowI)) (strictF (rowLiftTerm rowY) (rowLiftTerm rowI)))
      (.eq (quaternary resCode (rowLiftTerm rowU) (rowLiftTerm rowV) (rowLiftTerm rowResult) (rowLiftTerm rowPivot)) C1))
def weakRule8 : Form 8 :=
  .and (.eq (rowLiftTerm rowTag) C2)
    (.and (strictF (rowLiftTerm rowX) (rowLiftTerm rowI))
      (.eq (binary weakCode (rowLiftTerm rowU) (rowLiftTerm rowResult)) C1))

theorem rowRule_lift_exact : subst rowLift rowRule =
    .and (.eq (mspT (rowLiftTerm rowResult) (rowLiftTerm rowCap)) C0)
      (.or inputRule8 (.or resRule8 weakRule8)) := by
  unfold rowRule inputRule resRule weakRule inputRule8 resRule8 weakRule8 strictF rowLiftTerm
  simp only [subst,subst_binary,subst_quaternary,subst_lenT,subst_const_zero,subst_const_one,subst_c2,mspT]

theorem rowRule8_source : Derives [] (.imp rowPass8
    (.and (.eq (mspT (rowLiftTerm rowResult) (rowLiftTerm rowCap)) C0)
      (.or inputRule8 (.or resRule8 weakRule8)))) := by
  have hs := Derives.sub rowLift rowRule_source
  change Derives [] (.imp rowPass8 (subst rowLift rowRule)) at hs
  rw [rowRule_lift_exact] at hs; exact hs

def rowAssignmentClaim : Form 8 :=
  .imp (.and rowPass8 priorSat8) (sat1F (rowLiftTerm rowResult) A8)

theorem rowAssignment_source : Derives [] rowAssignmentClaim := by
  apply Derives.impI
  let Γ : List (Form 8) := [.and rowPass8 priorSat8]
  have h : Derives Γ (.and rowPass8 priorSat8) := Derives.hyp (by simp [Γ])
  have hr := Derives.impE (weak0 rowRule8_source) (Derives.andL h)
  have hp := Derives.andR h
  apply Derives.orE (Derives.andR hr)
  · have hI : Derives (inputRule8::Γ) inputRule8 := Derives.hyp (by simp)
    have hRef := Derives.impE (Derives.andL (wcons _ hp)) (Derives.andL (Derives.andR hI))
    exact Derives.impE (weak0 (input_assignment_source (rowLiftTerm rowResult) (rowLiftTerm rowPremise) A8))
      (Derives.andI (Derives.andR (Derives.andR hI)) hRef)
  · have hD : Derives (.or resRule8 weakRule8::Γ) (.or resRule8 weakRule8) := Derives.hyp (by simp)
    apply Derives.orE hD
    · have hR : Derives (resRule8::.or resRule8 weakRule8::Γ) resRule8 := Derives.hyp (by simp)
      have hj := Derives.andL (Derives.andR hR)
      have hu := Derives.impE (Derives.andL (Derives.andR (wcons _ (wcons _ hp)))) (Derives.andL hj)
      have hv := Derives.impE (Derives.andR (Derives.andR (wcons _ (wcons _ hp)))) (Derives.andR hj)
      exact Derives.impE (weak0 (resolutionCode_source (rowLiftTerm rowU) (rowLiftTerm rowV)
        (rowLiftTerm rowResult) (rowLiftTerm rowPivot) A8))
        (Derives.andI (Derives.andR (Derives.andR hR)) (Derives.andI hu hv))
    · have hW : Derives (weakRule8::.or resRule8 weakRule8::Γ) weakRule8 := Derives.hyp (by simp)
      have hu := Derives.impE (Derives.andL (Derives.andR (wcons _ (wcons _ hp)))) (Derives.andL (Derives.andR hW))
      exact Derives.impE (weak0 (weakeningCode_source (rowLiftTerm rowU) (rowLiftTerm rowResult) A8))
        (Derives.andI (Derives.andR (Derives.andR hW)) hu)

theorem archived_rowAssignment : Archived.PrintedProvable (Archived.closeAll rowAssignmentClaim) :=
  exact_archived_transfer _ rowAssignment_source

-- Paid conjunction scanner over concrete SAT-valued row/base flags.
-- New auxiliary Codes only; original proofCode and packed fields unchanged.
def rowSatFlag : Code 4 := .compose
  (binary satCode (rowField (.var 1) (.var 2) (.var 0) C0) (.var 3))
def baseSatFlag : Code 4 := .compose
  (binary satCode (sliceT (.var 1) (.var 2) (.var 0)) (.var 3))
def flagStep (f : Code 4) : Code 5 := .compose
  (mulT (.var 0) (.app f (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ))))
def flagScan (f : Code 4) : Code 4 := scanC (flagStep f)

theorem sat_boolean_at {n : Nat} (a assignment : Term n) :
    Derives [] (boolForm (binary satCode a assignment)) :=
  bool_replace _ _ (eq_symm_object (satCode_expand a assignment)) (satScan_bool3 a a assignment)

theorem rowSatFlag_bool : Derives [] (boolForm (.app rowSatFlag (vars 4))) := by
  have he : Derives [] (.eq (.app rowSatFlag (vars 4))
    (binary satCode (rowField (.var 1) (.var 2) (.var 0) C0) (.var 3))) :=
      Derives.ax (Ax.term _)
  exact bool_replace _ _ (eq_symm_object he) (sat_boolean_at _ _)

theorem baseSatFlag_bool : Derives [] (boolForm (.app baseSatFlag (vars 4))) := by
  have he : Derives [] (.eq (.app baseSatFlag (vars 4))
    (binary satCode (sliceT (.var 1) (.var 2) (.var 0)) (.var 3))) :=
      Derives.ax (Ax.term _)
  exact bool_replace _ _ (eq_symm_object he) (sat_boolean_at _ _)

theorem flag_bool_first (f : Code 4) (i : Term 4)
    (hf : Derives [] (boolForm (.app f (vars 4)))) : Derives [] (boolForm (appY f i)) := by
  have hs := Derives.sub (changeFirst i) hf
  simpa only [List.map_nil,subst_bool,subst_app_vars,appY,changeFirst] using hs

theorem flag_step_boolean (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.imp (boolForm (.var 0)) (boolForm (.app (flagStep f) (vars 5)))) := by
  apply Derives.impI
  let t : Term 5 := mulT (.var 0) (.app f (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ)))
  have he : Derives [boolForm (.var 0)] (.eq (.app (flagStep f) (vars 5)) t) := Derives.ax (Ax.term t)
  let s : Sub 4 5 := Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ)
  have hs := Derives.sub s hf
  have hb : Derives [] (boolForm (.app f s)) := by simpa only [List.map_nil,subst_bool,subst_app_vars] using hs
  exact bool_replace _ _ (eq_symm_object he) (bool_mul_obj _ _ (Derives.hyp (by simp)) (weak0 hb))

theorem flagStep_matrix (f : Code 4) (r p : Term 4) :
    Derives [] (.eq (appStep (flagStep f) r p) (mulT r (appY f (lenT p)))) := by
  let t : Term 5 := mulT (.var 0) (.app f (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ)))
  let s : Sub 5 4 := Fin.cases r (Fin.cases p (xVars 3))
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have hflag : substTerm s (.app f (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ))) = appY f (lenT p) := by
    unfold appY
    change Term.app f _ = Term.app f _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ k=>rfl
  have he : substTerm s t=mulT r (appY f (lenT p)) := by
    unfold t mulT
    rw [subst_binary,hflag]; rfl
  rw [he] at hform; exact hform

theorem flag_scan_bool (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (boolForm (appY (flagScan f) (.var 0))) :=
  scan_all_elim (flagStep f) (paid_scan_boolean (flagStep f) (flag_step_boolean f hf))

def flagDesc (f : Code 4) : Form 4 :=
  .and (.eq (appY (flagScan f) (.var 0)) C1) (.eq (appY f (lenT (.var 0))) C1)

theorem flagStep_decode (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4))))
    {Γ : List (Form 4)}
    (h : Derives Γ (.eq (appStep (flagStep f) (appY (flagScan f) (.var 0)) (.var 0)) C1)) :
    Derives Γ (flagDesc f) := by
  have ht := eq_trans_obj (eq_symm_object (weak0 (flagStep_matrix f (appY (flagScan f) (.var 0)) (.var 0)))) h
  exact bool_product_one _ _ (weak0 (flag_scan_bool f hf)) (weak0 (flag_bool_first f (lenT (.var 0)) hf)) ht

theorem flagEven_rule (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.imp (.not (.eq (.var 0) z)) (.imp (.eq (appY (flagScan f) (mul two (.var 0))) C1) (flagDesc f))) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form 4) := [.eq (appY (flagScan f) (mul two (.var 0))) C1,.not (.eq (.var 0) z)]
  have h : Derives Γ (.eq (appY (flagScan f) (mul two (.var 0))) C1) := Derives.hyp (by simp [Γ])
  have hn : Derives Γ (.not (.eq (.var 0) z)) := Derives.hyp (by simp [Γ])
  have he := Derives.impE (weak0 (exact_even_rec (flagStep f) (flag_step_boolean f hf))) hn
  exact flagStep_decode f hf (eq_trans_obj (eq_symm_object he) h)

theorem flagOdd_rule (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.imp (.eq (appY (flagScan f) (succ (mul two (.var 0)))) C1) (flagDesc f)) := by
  apply Derives.impI
  have h : Derives [.eq (appY (flagScan f) (succ (mul two (.var 0)))) C1]
      (.eq (appY (flagScan f) (succ (mul two (.var 0)))) C1) := Derives.hyp (by simp)
  exact flagStep_decode f hf (eq_trans_obj
    (eq_symm_object (weak0 (exact_odd_rec (flagStep f) (flag_step_boolean f hf)))) h)

theorem flagHalf4 (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.imp (.and (.not (.eq (.var 0) z)) (.eq (appY (flagScan f) (.var 0)) C1))
      (subst (changeFirst (ms (.var 0) one)) (flagDesc f))) :=
  half_rule (flagScan f) (flagDesc f) (flagEven_rule f hf) (flagOdd_rule f hf)

def flagHalf5 (f : Code 4) : Form 5 :=
  .imp (.and (.not (.eq (yvar : Term 5) C0)) (passAt (flagScan f) yvar))
       (.and (passAt (flagScan f) hvar) (.eq (idxCode f (lenT hvar)) C1))

theorem flagHalf5_source (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (flagHalf5 f) := by
  let t : Term 4 := ms (.var 0) one
  have h4 := flagHalf4 f hf
  have he : subst (changeFirst t) (flagDesc f) =
      .and (.eq (appY (flagScan f) t) C1) (.eq (appY f (lenT t)) C1) := by
    unfold flagDesc
    simp only [subst,subst_appY_first,subst_const_one,subst_lenT,substTerm,changeFirst]
    rfl
  change Derives [] (.imp (.and (.not (.eq (.var 0) z)) (.eq (appY (flagScan f) (.var 0)) C1))
    (subst (changeFirst t) (flagDesc f))) at h4
  rw [he] at h4
  let s : Sub 4 5 := Fin.cases yvar param
  have hs := Derives.sub s h4
  have h0 : s 0=(yvar : Term 5) := rfl
  have hp : substTerm s t = (hvar : Term 5) := by
    unfold t hvar
    rw [←msT_eq]
    change substTerm s (mspT (.var 0) C1) = ms yvar one
    rw [←msT_eq]; simp only [mspT,subst_binary,subst_const_one,substTerm,s]; rfl
  have hY (g : Code 4) (u : Term 4) : substTerm s (appY g u) = idxCode g (substTerm s u) := shift_idx _ _
  simpa only [List.map_nil,flagHalf5,subst,subst_const_one,subst_zero_hist,hY,substTerm,h0,hp,subst_lenT,passAt] using hs

-- Numeric i is arbitrary; unlike earlier paid q queries, no representation
-- of i as a prefix length is assumed. This supports actual proof pointers.
def flagAllInv (f : Code 4) (q : Term 5) : Form 5 :=
  .imp (.and (passAt (flagScan f) q) (strictF (qvar : Term 5) (lenT q)))
       (.eq (idxCode f qvar) C1)

theorem flagAll_base (f : Code 4) : Derives [] (flagAllInv f C0) := by
  apply Derives.impI
  have h : Derives [.and (passAt (flagScan f) C0) (strictF (qvar : Term 5) (lenT C0))]
      (.and (passAt (flagScan f) C0) (strictF (qvar : Term 5) (lenT C0))) := Derives.hyp (by simp)
  have hl := replace_le_right (weak0 len_zero_obj) (Derives.andL (Derives.andR h))
  have he := Derives.impE (weak0 (zeroLe_source qvar)) hl
  exact Derives.falseE (Derives.notE (Derives.andR (Derives.andR h)) (eq_trans_obj he (eq_symm_object (weak0 len_zero_obj))))

theorem flagAll_half (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.imp (flagAllInv f hvar) (flagAllInv f yvar)) := by
  apply Derives.impI; apply Derives.impI
  let q : Term 5 := yvar
  let i : Term 5 := qvar
  let p : Term 5 := hvar
  let head : Form 5 := .and (passAt (flagScan f) q) (strictF i (lenT q))
  let Γ : List (Form 5) := [head, flagAllInv f p]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hi : Derives Γ (flagAllInv f p) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hlen := unary_congr_obj .len _ _ he
    have hh := strict_transport _ _ _ _ (Derives.eqRefl _) hlen (wcons _ (Derives.andR h))
    have hz := eq_trans_obj (eq_symm_object (idx_congr (flagScan f) q C0 he)) (wcons _ (Derives.andL h))
    exact Derives.impE (weak0 (flagAll_base f)) (Derives.andI hz hh)
  · let Δ : List (Form 5) := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hd := Derives.impE (weak0 (flagHalf5_source f hf)) (Derives.andI hn (wcons _ (Derives.andL h)))
    have hl : Derives Δ (.eq (lenT q) (succT (lenT p))) := by
      simpa only [msT_eq,p,hvar,q] using Derives.impE (weak0 (len_half_obj q)) hn
    have hh := strict_transport _ _ _ _ (Derives.eqRefl _) hl (wcons _ (Derives.andR h))
    have hs := primitive_strict_succ i (lenT p) hh
    apply Derives.orE hs
    · have ht : Derives (strictF i (lenT p)::Δ) (strictF i (lenT p)) := Derives.hyp (by simp)
      exact Derives.impE (wcons _ (wcons _ hi)) (Derives.andI (wcons _ (Derives.andL hd)) ht)
    · have he : Derives (.eq i (lenT p)::Δ) (.eq i (lenT p)) := Derives.hyp (by simp)
      exact eq_trans_obj (idx_congr f i _ he) (wcons _ (Derives.andR hd))

def flagAllOpen (f : Code 4) : OpenFormula 5 :=
  .imp (.and (.eq (idxCode (flagScan f) yvar) C1) (strictOpen qvar (lenT yvar)))
       (.eq (idxCode f qvar) C1)

theorem flagAll_paid (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.all (embedOpen (flagAllOpen f))) := by
  have he : embedOpen (flagAllOpen f) = flagAllInv f yvar := rfl
  have hbase : pindBase (flagAllOpen f) = subst (plug (z : Term 4)) (flagAllInv f C0) := by
    unfold pindBase instanceOf flagAllOpen flagAllInv passAt strictF strictOpen
    simp only [embedOpen,subst]
    have hY : substTerm (plug (z : Term 4)) (idxCode (flagScan f) yvar) =
        substTerm (plug (z : Term 4)) (idxCode (flagScan f) C0) := by
      unfold idxCode
      change Term.app (flagScan f) _ = Term.app (flagScan f) _
      congr; funext j; cases j using Fin.cases with
      | zero=>exact (subst_const_zero _).symm
      | succ j=>rfl
    have hL : substTerm (plug (z : Term 4)) (lenT yvar) =
        substTerm (plug (z : Term 4)) (lenT C0) := by
      simp only [subst_lenT,subst_const_zero]; rfl
    rw [hY,hL]
  have hb : Derives [] (pindBase (flagAllOpen f)) := by
    rw [hbase]; exact Derives.sub (plug z) (flagAll_base f)
  have hstep : Derives [] (.all (.imp (pindParent (flagAllOpen f)) (embedOpen (flagAllOpen f)))) := by
    apply Derives.allI
    rw [he]
    have hp : pindParent (flagAllOpen f) = flagAllInv f hvar := by
      unfold pindParent flagAllOpen flagAllInv passAt strictOpen strictF
      change subst (changeFirst hvar) _ = _
      simp only [embedOpen,subst,sub_idx_first,subst_const_one,subst_lenT]
      rfl
    rw [hp]; exact flagAll_half f hf
  exact Derives.impE (Derives.impE (Derives.ax (Ax.induction (flagAllOpen f))) hb) hstep

theorem archived_rowSat_flagAll : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen (flagAllOpen rowSatFlag)))) :=
  exact_archived_transfer _ (flagAll_paid rowSatFlag rowSatFlag_bool)
theorem archived_baseSat_flagAll : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen (flagAllOpen baseSatFlag)))) :=
  exact_archived_transfer _ (flagAll_paid baseSatFlag baseSatFlag_bool)

#print axioms rowSatFlag_bool
#print axioms baseSatFlag_bool
#print axioms flagStep_matrix
#print axioms flagHalf5_source
#print axioms flagAll_half
#print axioms flagAll_paid
#print axioms archived_rowSat_flagAll
#print axioms archived_baseSat_flagAll
#print axioms rowRule_lift_exact
#print axioms rowRule8_source
#print axioms rowAssignment_source
#print axioms archived_rowAssignment
#print axioms resCode_expand
#print axioms resCode_components
#print axioms literalMatchAt_congr
#print axioms literal_to_satCode
#print axioms satCode_extract
#print axioms resolutionCode_source
#print axioms archived_resolutionCode
#print axioms resPaid_base
#print axioms resPaid_half
#print axioms all_paid_resolution
#print axioms paid_resolution_at
#print axioms res_scan_bool_at
#print axioms res_half_at
#print axioms res_half_decode
#print axioms resLiteral_congr
#print axioms zeroPersist_at
#print axioms bit_dominated_index
#print axioms resClock_domA
#print axioms resClock_domB
#print axioms resClock_domR
end
end D2130
