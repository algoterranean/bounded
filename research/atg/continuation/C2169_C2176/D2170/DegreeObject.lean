namespace D2170
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2154 D2162
noncomputable section
set_option maxHeartbeats 8000000

-- Literal historical BinaryPVSelect predecessor, not a new arithmetic oracle.
def predV {n : Nat} (q : Term n) : Term n := unary ATG.BinaryPVSelect.predCode q
def predG : Code 0 := .compose z
def predEven : Code 2 := .compose (succ (mul two (.var 0)))
def predOdd : Code 2 := .compose (mul two (.var 1))
def predB : Code 1 := .compose (.var 0)
theorem predCode_exact : ATG.BinaryPVSelect.predCode = .notation predG predEven predOdd predB := rfl

theorem appStep1_exact (f : Code 2) (a b : Term 1) :
    appStep f a b = binary f a b := by
  unfold appStep binary; congr; funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    have he : j=0 := by apply Fin.ext; omega
    subst j; rfl

theorem predB_exact {n : Nat} (q : Term n) : Derives [] (.eq (unary predB q) q) := by
  have h := Derives.sub (fun _=>q) (Derives.ax (Ax.term (.var 0 : Term 1)) :
    Derives [] (embedOpen (termAxiom (.var 0 : Term 1))))
  simpa only [List.map_nil,subst,termAxiom,embedOpen,subst_app_vars,substTerm] using h

theorem predG_exact {n : Nat} : Derives [] (.eq (.app predG (Fin.elim0 : Fin 0→Term n)) C0) := by
  have h := Derives.sub (Fin.elim0 : Sub 0 n) (Derives.ax (Ax.term (z : Term 0)) :
    Derives [] (embedOpen (termAxiom (z : Term 0))))
  simpa only [List.map_nil,subst,termAxiom,embedOpen,subst_app_vars,subst_zero_hist] using h

theorem predEven_exact {n : Nat} (r p : Term n) :
    Derives [] (.eq (binary predEven r p) (succT (mulT C2 r))) := by
  let t : Term 2 := succ (mul two (.var 0))
  let s : Sub 2 n := Fin.cases r (fun _=>p)
  have h := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have h' : Derives [] (.eq (.app predEven s) (substTerm s t)) := by
    simpa only [List.map_nil,subst,termAxiom,embedOpen,subst_app_vars,predEven,t] using h
  have hsucc (u : Term 2) : substTerm s (succ u)=succT (substTerm s u) := rfl
  have h0 : s 0=r := rfl
  simpa only [t,hsucc,subst_mul_hist,subst_two_hist,substTerm,h0,mulT_eq] using h'

theorem predOdd_exact {n : Nat} (r p : Term n) :
    Derives [] (.eq (binary predOdd r p) (mulT C2 p)) := by
  let t : Term 2 := mul two (.var 1)
  let s : Sub 2 n := Fin.cases r (fun _=>p)
  have h := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have h' : Derives [] (.eq (.app predOdd s) (substTerm s t)) := by
    simpa only [List.map_nil,subst,termAxiom,embedOpen,subst_app_vars,predOdd,t] using h
  have h1 : s 1=p := rfl
  simpa only [t,subst_mul_hist,subst_two_hist,substTerm,h1,mulT_eq] using h'

theorem pred_zero {n : Nat} : Derives [] (.eq (predV (C0:Term n)) C0) := by
  have h : Derives [] (embedOpen (.imp (.le (appBase predG) (appY predB z))
      (.eq (appY ATG.BinaryPVSelect.predCode z) (appBase predG)))) := by
    apply Derives.ax
    rw [predCode_exact]
    exact Ax.notation predG predEven predOdd predB _ (by simp [notationAxioms,yVar])
  have h' : Derives [] (.imp (.le (.app predG (Fin.elim0 : Fin 0→Term 1)) (unary predB C0))
      (.eq (predV C0) (.app predG (Fin.elim0 : Fin 0→Term 1)))) := by
    have he : appBase predG = .app predG (Fin.elim0 : Fin 0→Term 1) := by
      unfold appBase; congr; funext j; exact Fin.elim0 j
    rw [he,appY_unary,appY_unary] at h
    exact h
  have hs := Derives.sub (fun _=>(C0:Term n)) h'
  have H : Derives [] (.imp (.le (.app predG (Fin.elim0 : Fin 0→Term n)) (unary predB C0))
      (.eq (predV C0) (.app predG (Fin.elim0 : Fin 0→Term n)))) := by
    have h0 : substTerm (fun _=>(C0:Term n)) (.app predG (Fin.elim0 : Fin 0→Term 1)) =
      .app predG (Fin.elim0 : Fin 0→Term n) := by
      change Term.app predG _ = Term.app predG _
      congr; funext j; exact Fin.elim0 j
    simpa only [List.map_nil,subst,subst_unary,subst_const_zero,predV,h0] using hs
  have hg : Derives [] (.le (.app predG (Fin.elim0 : Fin 0→Term n)) (unary predB C0)) :=
    replace_le_right (eq_symm_object (predB_exact (C0:Term n)))
      (replace_le_left (eq_symm_object predG_exact) (refl_source C0))
  exact eq_trans_obj (Derives.impE H hg) predG_exact

-- Actual guarded matrices, still the old predecessor definition.
theorem predEven_guarded {n : Nat} (p : Term n) :
    Derives [] (.imp (.and (.not (.eq p C0))
      (.le (succT (mulT C2 (predV p))) (mulT C2 p)))
      (.eq (predV (mulT C2 p)) (succT (mulT C2 (predV p))))) := by
  have h : Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z))
    (.le (appStep predEven (appY ATG.BinaryPVSelect.predCode (.var 0)) (.var 0))
      (appY predB (mul two (.var 0)))))
    (.eq (appY ATG.BinaryPVSelect.predCode (mul two (.var 0)))
      (appStep predEven (appY ATG.BinaryPVSelect.predCode (.var 0)) (.var 0))))) := by
    apply Derives.ax; rw [predCode_exact]
    exact Ax.notation predG predEven predOdd predB _ (by simp [notationAxioms,yVar])
  have h' : Derives [] (.imp (.and (.not (.eq (.var 0 : Term 1) C0))
    (.le (binary predEven (predV (.var 0)) (.var 0)) (unary predB (mulT C2 (.var 0)))))
    (.eq (predV (mulT C2 (.var 0))) (binary predEven (predV (.var 0)) (.var 0)))) := by
    simp only [embedOpen,appStep1_exact,appY_unary,←mulT_eq,predV] at h
    exact h
  have hs := Derives.sub (fun _=>p) h'
  have hg : Derives [] (.imp (.and (.not (.eq p C0))
    (.le (binary predEven (predV p) p) (unary predB (mulT C2 p))))
    (.eq (predV (mulT C2 p)) (binary predEven (predV p) p))) := by
    simpa only [List.map_nil,subst,predV,subst_unary,mulT,subst_binary,subst_const_zero,subst_c2,substTerm] using hs
  apply Derives.impI
  let H : Form n := .and (.not (.eq p C0)) (.le (succT (mulT C2 (predV p))) (mulT C2 p))
  have hh : Derives [H] H := Derives.hyp (by simp)
  have he : Derives [H] (.eq (binary predEven (predV p) p) (succT (mulT C2 (predV p)))) :=
    weak0 (predEven_exact (predV p) p)
  have hb := replace_le_right (eq_symm_object (weak0 (predB_exact (mulT C2 p))))
    (replace_le_left (eq_symm_object he) (Derives.andR hh))
  exact eq_trans_obj (Derives.impE (weak0 hg) (Derives.andI (Derives.andL hh) hb)) he

theorem pred_odd {n : Nat} (p : Term n) :
    Derives [] (.eq (predV (succT (mulT C2 p))) (mulT C2 p)) := by
  have h : Derives [] (embedOpen (.imp
    (.le (appStep predOdd (appY ATG.BinaryPVSelect.predCode (.var 0)) (.var 0))
      (appY predB (succ (mul two (.var 0)))))
    (.eq (appY ATG.BinaryPVSelect.predCode (succ (mul two (.var 0))))
      (appStep predOdd (appY ATG.BinaryPVSelect.predCode (.var 0)) (.var 0))))) := by
    apply Derives.ax; rw [predCode_exact]
    exact Ax.notation predG predEven predOdd predB _ (by simp [notationAxioms,yVar])
  have h' : Derives [] (.imp
    (.le (binary predOdd (predV (.var 0 : Term 1)) (.var 0)) (unary predB (succT (mulT C2 (.var 0)))))
    (.eq (predV (succT (mulT C2 (.var 0)))) (binary predOdd (predV (.var 0)) (.var 0)))) := by
    simp only [embedOpen,appStep1_exact,appY_unary,←mulT_eq,predV] at h; exact h
  have hs := Derives.sub (fun _=>p) h'
  have hg : Derives [] (.imp
    (.le (binary predOdd (predV p) p) (unary predB (succT (mulT C2 p))))
    (.eq (predV (succT (mulT C2 p))) (binary predOdd (predV p) p))) := by
    simpa only [List.map_nil,subst,predV,subst_unary,subst_succT,mulT,subst_binary,subst_c2,substTerm] using hs
  have he := predOdd_exact (predV p) p
  have hl := mono_apply (mulT C2 p) (mulT C2 p) (refl_source (mulT C2 p))
  have hb := replace_le_right (eq_symm_object (predB_exact _)) (replace_le_left (eq_symm_object he) hl)
  exact eq_trans_obj (Derives.impE hg hb) he

def predGoodF {n : Nat} (q : Term n) : Form n :=
  .imp (.not (.eq q C0)) (.eq (succT (predV q)) q)

theorem predGood_base {n : Nat} : Derives [] (predGoodF (C0:Term n)) := by
  apply Derives.impI
  have h : Derives [.not (.eq (C0:Term n) C0)] (.not (.eq C0 C0)) := Derives.hyp (by simp)
  exact Derives.falseE (Derives.notE h (Derives.eqRefl C0))

theorem predGood_half {n : Nat} (q : Term n) :
    Derives [] (.imp (predGoodF (mspT q C1)) (predGoodF q)) := by
  apply Derives.impI; apply Derives.impI
  let p := mspT q C1
  let Γ : List (Form n) := [.not (.eq q C0),predGoodF p]
  have hn : Derives Γ (.not (.eq q C0)) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (predGoodF p) := Derives.hyp (by simp [Γ])
  have hp : Derives [] (.or (.eq q (mulT C2 p)) (.eq q (succT (mulT C2 p)))) := by
    simpa only [p,mulT_eq,msT_eq] using parity_obj q
  apply Derives.orE (weak0 hp)
  · let Δ := .eq q (mulT C2 p)::Γ
    have he : Derives Δ (.eq q (mulT C2 p)) := Derives.hyp (by simp [Δ])
    have hn' : Derives Δ (.not (.eq p C0)) := by
      apply Derives.notI
      have hz : Derives (.eq p C0::Δ) (.eq p C0) := Derives.hyp (by simp)
      exact Derives.notE (wcons _ (wcons _ hn))
        (eq_trans_obj (wcons _ he) (eq_trans_obj (binary_congr_right .mul C2 _ _ hz) (weak0 (mul_zero_obj C2))))
    have hP : Derives Δ (.eq (succT (predV p)) p) := Derives.impE (wcons _ ih) hn'
    have hD := eq_trans_obj (eq_symm_object (weak0 (double_succ_obj (predV p)) : Derives Δ _))
      (binary_congr_right .mul C2 _ _ hP)
    have hL := replace_le_right hD (mono_apply (succT (mulT C2 (predV p))) _ (weak0 (refl_source _)))
    have hR := Derives.impE (weak0 (predEven_guarded p)) (Derives.andI hn' hL)
    exact eq_trans_obj (unary_congr_obj .succ _ _ (unary_congr_obj ATG.BinaryPVSelect.predCode _ _ he))
      (eq_trans_obj (unary_congr_obj .succ _ _ hR) (eq_trans_obj hD (eq_symm_object he)))
  · have he : Derives (.eq q (succT (mulT C2 p))::Γ) (.eq q (succT (mulT C2 p))) := Derives.hyp (by simp)
    exact eq_trans_obj (unary_congr_obj .succ _ _ (unary_congr_obj ATG.BinaryPVSelect.predCode _ _ he))
      (eq_trans_obj (unary_congr_obj .succ _ _ (weak0 (pred_odd p))) (eq_symm_object he))

def predGoodO : OpenFormula 1 :=
  .imp (.not (.eq (.var 0) C0)) (.eq (succT (predV (.var 0))) (.var 0))
theorem predGood_sub {n m : Nat} (s : Sub n m) (q : Term n) :
    subst s (predGoodF q)=predGoodF (substTerm s q) := by
  simp only [predGoodF,subst,predV,subst_unary,subst_succT,subst_const_zero]
theorem predGood_paid : Derives [] (.all (embedOpen predGoodO)) := by
  have hE : embedOpen predGoodO = predGoodF (.var 0 : Term 1) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction predGoodO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,predGood_sub]; exact predGood_base
  · apply Derives.allI
    unfold pindParent; rw [hE,predGood_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using predGood_half (.var 0 : Term 1)
theorem predGood_at {n : Nat} (q : Term n) : Derives [] (predGoodF q) := by
  have h := reopen_first _ predGood_paid
  change Derives [] (predGoodF (.var 0 : Term 1)) at h
  have hs := Derives.sub (fun _=>q) h
  rw [predGood_sub] at hs; exact hs

-- Historical predecessor of paid smash: exactly the all-ones word of the
-- carrier length, using the same predecessor constructor as D2034 U_s.
def onesOf {n : Nat} (q : Term n) : Term n := predV (smashT q C1)

theorem neqZero_of_positive {n : Nat} {Γ : List (Form n)} (a : Term n)
    (h : Derives Γ (.le C1 a)) : Derives Γ (.not (.eq a C0)) := by
  have hn := succ_le_neq C0 a h
  apply Derives.notI
  exact Derives.notE (wcons _ hn) (eq_symm_object (Derives.hyp (by simp)))

theorem ones_succ {n : Nat} (q : Term n) :
    Derives [] (.eq (succT (onesOf q)) (smashT q C1)) :=
  Derives.impE (predGood_at (smashT q C1)) (neqZero_of_positive _ (smashPos_at q))

theorem ones_zero {n : Nat} : Derives [] (.eq (onesOf (C0:Term n)) C0) := by
  have h := eq_trans_obj (ones_succ (C0:Term n)) smashOne_zero
  exact succ_inj_source (onesOf C0) C0 h

theorem ones_half {n : Nat} (q : Term n) :
    Derives [] (.imp (.not (.eq q C0))
      (.eq (onesOf q) (succT (mulT C2 (onesOf (mspT q C1)))))) := by
  apply Derives.impI
  let p := mspT q C1
  let H := Form.not (.eq q C0)
  have hn : Derives [H] H := Derives.hyp (by simp)
  have h1 := eq_trans_obj (weak0 (ones_succ q) : Derives [H] _)
    (Derives.impE (weak0 (smashOne_half q)) hn)
  have h2 := binary_congr_right .mul C2 _ _ (eq_symm_object (weak0 (ones_succ p) : Derives [H] _))
  have h3 : Derives [H] (.eq (mulT C2 (succT (onesOf p))) (succT (succT (mulT C2 (onesOf p))))) :=
    weak0 (double_succ_obj (onesOf p))
  exact succ_inj_source _ _ (eq_trans_obj h1 (eq_trans_obj h2 h3))

theorem ones_congr {n : Nat} {Γ : List (Form n)} (q p : Term n) (he : Derives Γ (.eq q p)) :
    Derives Γ (.eq (onesOf q) (onesOf p)) :=
  unary_congr_obj ATG.BinaryPVSelect.predCode _ _ (smashOne_congr q p he)

-- Exact length and self-all-ones shape, established together without
-- assuming general length-invariance of the historical cap evaluator.
def onesShapeF {n : Nat} (q : Term n) : Form n :=
  .and (.eq (lenT (onesOf q)) (lenT q))
    (.eq (smashT (onesOf q) C1) (smashT q C1))

theorem onesShape_base {n : Nat} : Derives [] (onesShapeF (C0:Term n)) :=
  Derives.andI (unary_congr_obj .len _ _ ones_zero) (smashOne_congr _ _ ones_zero)

theorem onesShape_half {n : Nat} (q : Term n) :
    Derives [] (.imp (onesShapeF (mspT q C1)) (onesShapeF q)) := by
  apply Derives.impI
  let p := mspT q C1
  let Γ : List (Form n) := [onesShapeF p]
  have ih : Derives Γ (onesShapeF p) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have h1 := eq_trans_obj (ones_congr q C0 he) (weak0 ones_zero)
    exact Derives.andI (eq_trans_obj (unary_congr_obj .len _ _ h1) (unary_congr_obj .len _ _ (eq_symm_object he)))
      (eq_trans_obj (smashOne_congr _ _ h1) (smashOne_congr _ _ (eq_symm_object he)))
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have he := Derives.impE (weak0 (ones_half q)) hn
    have hn1 : Derives Δ (.not (.eq (onesOf q) C0)) := by
      apply Derives.notI
      exact Derives.notE (weak0 (succ_ne_zero_obj (mulT C2 (onesOf p)))) (eq_trans_obj (eq_symm_object (wcons _ he)) (Derives.hyp (by simp)))
    have hhalf := digit_half_at true (onesOf q) (onesOf p) he
    have hlen1 := Derives.impE (weak0 (len_half_obj (onesOf q))) hn1
    have hlen2 := Derives.impE (weak0 (len_half_obj q)) hn
    have hlen3 := unary_congr_obj .succ _ _ (eq_trans_obj (unary_congr_obj .len _ _ hhalf) (wcons _ (Derives.andL ih)))
    have hs1 := Derives.impE (weak0 (smashOne_half (onesOf q))) hn1
    have hs2 := Derives.impE (weak0 (smashOne_half q)) hn
    have hs3 := binary_congr_right .mul C2 _ _ (eq_trans_obj (smashOne_congr _ _ hhalf) (wcons _ (Derives.andR ih)))
    exact Derives.andI (eq_trans_obj hlen1 (eq_trans_obj hlen3 (eq_symm_object hlen2)))
      (eq_trans_obj hs1 (eq_trans_obj hs3 (eq_symm_object hs2)))

def onesShapeO : OpenFormula 1 :=
  .and (.eq (lenT (onesOf (.var 0))) (lenT (.var 0)))
    (.eq (smashT (onesOf (.var 0)) C1) (smashT (.var 0) C1))
theorem ones_sub {n m : Nat} (s : Sub n m) (q : Term n) :
    substTerm s (onesOf q)=onesOf (substTerm s q) := by
  simp only [onesOf,predV,subst_unary,smashT,subst_binary,subst_const_one]
theorem onesShape_sub {n m : Nat} (s : Sub n m) (q : Term n) :
    subst s (onesShapeF q)=onesShapeF (substTerm s q) := by
  simp only [onesShapeF,subst,ones_sub,subst_lenT,smashT,subst_binary,subst_const_one]
theorem onesShape_paid : Derives [] (.all (embedOpen onesShapeO)) := by
  have hE : embedOpen onesShapeO = onesShapeF (.var 0 : Term 1) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction onesShapeO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,onesShape_sub]; exact onesShape_base
  · apply Derives.allI
    unfold pindParent; rw [hE,onesShape_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using onesShape_half (.var 0 : Term 1)
theorem onesShape_at {n : Nat} (q : Term n) : Derives [] (onesShapeF q) := by
  have h := reopen_first _ onesShape_paid
  change Derives [] (onesShapeF (.var 0 : Term 1)) at h
  have hs := Derives.sub (fun _=>q) h
  rw [onesShape_sub] at hs; exact hs

theorem onesSelf_shape {n : Nat} (q : Term n) :
    Derives [] (.eq (succT (onesOf q)) (smashT (onesOf q) C1)) :=
  eq_trans_obj (ones_succ q) (eq_symm_object (Derives.andR (onesShape_at q)))

def onesCapF {n : Nat} (q b B : Term n) : Form n :=
  .eq (cappedT (onesOf q) b B) (cappedT q b B)
theorem onesCap_base {n : Nat} (b B : Term n) : Derives [] (onesCapF C0 b B) :=
  capped_congr _ _ b B ones_zero
theorem onesCap_half {n : Nat} (q b B : Term n) :
    Derives [] (.imp (onesCapF (mspT q C1) b B) (onesCapF q b B)) := by
  apply Derives.impI
  let p := mspT q C1
  let Γ : List (Form n) := [onesCapF p b B]
  have ih : Derives Γ (onesCapF p b B) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have h1 := capped_congr _ _ b B (ones_congr q C0 he)
    exact eq_trans_obj h1 (eq_trans_obj (weak0 (onesCap_base b B)) (eq_symm_object (capped_congr q C0 b B he)))
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have h1 := capped_congr _ _ b B (Derives.impE (weak0 (ones_half q)) hn)
    have h2 : Derives Δ (.eq (cappedT (succT (mulT C2 (onesOf p))) b B) (capT B (mulT b (cappedT (onesOf p) b B)))) :=
      weak0 (capped_odd (onesOf p) b B)
    have hI : Derives Δ (onesCapF p b B) := wcons _ ih
    have h3 := capValue_congr B _ _ (binary_congr_right .mul b _ _ hI)
    have h4 := eq_symm_object (Derives.impE (weak0 (capped_half q b B)) hn)
    exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 h4))

def onesCapO : OpenFormula 3 := .eq (cappedT (onesOf (.var 0)) (.var 1) (.var 2)) (cappedT (.var 0) (.var 1) (.var 2))
theorem onesCap_sub {n m : Nat} (s : Sub n m) (q b B : Term n) :
    subst s (onesCapF q b B)=onesCapF (substTerm s q) (substTerm s b) (substTerm s B) := by
  simp only [onesCapF,cappedT,subst,subst_ternary,ones_sub]
theorem onesCap_paid : Derives [] (.all (embedOpen onesCapO)) := by
  have hE : embedOpen onesCapO = onesCapF (.var 0 : Term 3) (.var 1) (.var 2) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction onesCapO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,onesCap_sub]; exact onesCap_base _ _
  · apply Derives.allI
    unfold pindParent; rw [hE,onesCap_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using onesCap_half (.var 0 : Term 3) (.var 1) (.var 2)
theorem onesCap_at {n : Nat} (q b B : Term n) : Derives [] (onesCapF q b B) := by
  have h := reopen_first _ onesCap_paid
  change Derives [] (onesCapF (.var 0 : Term 3) (.var 1) (.var 2)) at h
  have hs := Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) h
  rw [onesCap_sub] at hs; exact hs

-- Actual marked all-ones unary degree: append the one marker to the exact
-- unmarked all-ones word. Because every bit is one, dropping either end
-- yields the same numeric payload. This is the original code shape.
def markedDegree {n : Nat} (q : Term n) : Term n := succT (mulT C2 (onesOf q))

theorem marked_half {n : Nat} (q : Term n) :
    Derives [] (.eq (mspT (markedDegree q) C1) (onesOf q)) :=
  digit_half_at true (markedDegree q) (onesOf q) (Derives.eqRefl _)

theorem marked_len {n : Nat} (q : Term n) :
    Derives [] (.eq (lenT (markedDegree q)) (succT (lenT q))) := by
  have hn : Derives [] (.not (.eq (markedDegree q) C0)) := succ_ne_zero_obj _
  have h1 := Derives.impE (len_half_obj (markedDegree q)) hn
  have h2 := unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ (marked_half q))
  have h3 := unary_congr_obj .succ _ _ (Derives.andL (onesShape_at q))
  exact eq_trans_obj h1 (eq_trans_obj h2 h3)

theorem marked_shape {n : Nat} (q : Term n) :
    Derives [] (.eq (succT (markedDegree q)) (smashT (markedDegree q) C1)) := by
  have hn : Derives [] (.not (.eq (markedDegree q) C0)) := succ_ne_zero_obj _
  have h1 := eq_symm_object (double_succ_obj (onesOf q))
  have h2 := binary_congr_right .mul C2 _ _ (onesSelf_shape q)
  have h3 := binary_congr_right .mul C2 _ _ (eq_symm_object (smashOne_congr _ _ (marked_half q)))
  have h4 := eq_symm_object (Derives.impE (smashOne_half (markedDegree q)) hn)
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 h4))

theorem marked_cap {n : Nat} (q b B : Term n) :
    Derives [] (.eq (cappedT (mspT (markedDegree q) C1) b B) (cappedT q b B)) :=
  eq_trans_obj (capped_congr _ _ b B (marked_half q)) (onesCap_at q b B)

theorem archived_predGood : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen predGoodO))) :=
  exact_archived_transfer _ predGood_paid
theorem archived_onesShape : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen onesShapeO))) :=
  exact_archived_transfer _ onesShape_paid
theorem archived_onesCap : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen onesCapO))) :=
  exact_archived_transfer _ onesCap_paid

-- Cap lower bounds on an arbitrary joined common carrier.
theorem cappedPositive {n : Nat} {Γ : List (Form n)} (q a B : Term n)
    (hB : Derives Γ (.le C1 B)) (ha : Derives Γ (.le C2 a)) :
    Derives Γ (.le C1 (cappedT q a B)) := by
  have hL : Derives Γ (.le C1 (succT (lenT q))) :=
    Derives.impE (Derives.andR (weak0 (shift_source C0 (lenT q)))) (weak0 (zero_le_term _))
  have hG := Derives.impE (weak0 (capGrow_at q a B)) (Derives.andI hB ha)
  exact le_trans _ _ _ (cap_lower B _ C1 hB hL) hG

theorem joinDominates {n : Nat} {Γ : List (Form n)} (r q a B : Term n)
    (hB : Derives Γ (.le C1 B)) (ha : Derives Γ (.le C2 a))
    (hq : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.and (.le (cappedT r a B) (cappedT (joinClock r q) a B))
      (.le (cappedT q a B) (cappedT (joinClock r q) a B))) := by
  let x := cappedT r a B
  let y := cappedT q a B
  have hx := cappedPositive r a B hB ha
  have hy := cappedPositive q a B hB ha
  have hxB : Derives Γ (.le x B) := weak0 (capped_bound r a B)
  have hyB : Derives Γ (.le y B) := weak0 (capped_bound q a B)
  have hm1 := mul_mono x x C1 y (weak0 (refl_source x)) hy
  have hm2 := mul_mono C1 x y y hx (weak0 (refl_source y))
  have hL1 := cap_lower B (mulT x y) x hxB (replace_le_left (weak0 (mulRightOne x)) hm1)
  have hL2 := cap_lower B (mulT x y) y hyB
    (replace_le_left (Derives.andR (Derives.andR (weak0 (numArith_at y)))) hm2)
  have he := Derives.impE (weak0 (cappedJoin_at r q a B)) (Derives.andI hB hq)
  exact Derives.andI (replace_le_right (eq_symm_object he) hL1)
    (replace_le_right (eq_symm_object he) hL2)

-- Nonzero paid degree at host base a≥2 dominates the host-size cap,
-- since one multiplication by a starts from an actual positive prior.
theorem capHost {n : Nat} {Γ : List (Form n)} (q a B : Term n)
    (hB : Derives Γ (.le C1 B)) (ha : Derives Γ (.le C2 a))
    (hq : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.le (capT B a) (cappedT q a B)) := by
  have hp := cappedPositive (mspT q C1) a B hB ha
  have hm := mul_mono a a C1 (cappedT (mspT q C1) a B) (weak0 (refl_source a)) hp
  have hm' := replace_le_left (weak0 (mulRightOne a)) hm
  have hc := Derives.impE (weak0 (cap_mono B B a (mulT a (cappedT (mspT q C1) a B))))
    (Derives.andI (weak0 (refl_source B)) hm')
  exact replace_le_right (eq_symm_object (Derives.impE (weak0 (capped_half q a B)) hq)) hc

def coreClock {n : Nat} (r q l : Term n) : Term n :=
  joinClock (joinClock (joinClock (joinClock r q) l) C1) C1

-- For length accounting we choose the carrier orientation that appends
-- old positive q first, then preserves its positivity while adding the
-- arbitrary L-carrier l. This definition uses join l (join r q).
def coreClockExact {n : Nat} (r q l : Term n) : Term n :=
  joinClock (joinClock (joinClock l (joinClock r q)) C1) C1

def commonBoundF {m : Nat} (r q l c P b T a B n L : Term m) : Form m :=
  .imp (.and (.eq (cappedT r c P) P)
    (.and (.eq (cappedT q b T) T)
      (.and (.not (.eq q C0))
        (.and (.le C1 P) (.and (.le P B)
          (.and (.le C1 T) (.and (.le T B)
            (.and (.le c a) (.and (.le b a) (.and (.le C2 a)
              (.and (.le n a) (.le L (succT (lenT l))))))))))))))
    (.le (capT B (addT (addT P T) (addT n L))) (cappedT (coreClockExact r q l) a B))

theorem commonBound_source {m : Nat} (r q l c P b T a B n L : Term m) :
    Derives [] (commonBoundF r q l c P b T a B n L) := by
  apply Derives.impI
  let H : Form m := .and (.eq (cappedT r c P) P)
    (.and (.eq (cappedT q b T) T)
      (.and (.not (.eq q C0))
        (.and (.le C1 P) (.and (.le P B)
          (.and (.le C1 T) (.and (.le T B)
            (.and (.le c a) (.and (.le b a) (.and (.le C2 a)
              (.and (.le n a) (.le L (succT (lenT l)))))))))))))
  have h : Derives [H] H := Derives.hyp (by simp)
  have h0 := Derives.andR h
  have h1 := Derives.andR h0
  have h2 := Derives.andR h1
  have h3 := Derives.andR h2
  have h4 := Derives.andR h3
  have h5 := Derives.andR h4
  have h6 := Derives.andR h5
  have h7 := Derives.andR h6
  have h8 := Derives.andR h7
  have h9 := Derives.andR h8
  have hq := Derives.andL h1
  have hB := le_trans _ _ _ (Derives.andL h2) (Derives.andL h3)
  have ha := Derives.andL h8
  have hp : Derives [H] (.le P (cappedT r a B)) :=
    Derives.impE (weak0 (capAttainedLower_source r c P a B))
      (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL h2) (Derives.andI (Derives.andL h3) (Derives.andL h6))))
  have ht : Derives [H] (.le T (cappedT q a B)) :=
    Derives.impE (weak0 (capAttainedLower_source q b T a B))
      (Derives.andI (Derives.andL h0) (Derives.andI (Derives.andL h4) (Derives.andI (Derives.andL h5) (Derives.andL h7))))
  let q1 := joinClock r q
  let q2 := joinClock l q1
  have hd1 := joinDominates r q a B hB ha hq
  have hq1 := join_positive r q hq
  have hd2 := joinDominates l q1 a B hB ha hq1
  have hq2 := join_positive l q1 hq1
  have hP := le_trans _ _ _ (Derives.andR (weak0 (cap_bound B P))) (le_trans _ _ _ hp
    (le_trans _ _ _ (Derives.andL hd1) (Derives.andR hd2)))
  have hT := le_trans _ _ _ (Derives.andR (weak0 (cap_bound B T))) (le_trans _ _ _ ht
    (le_trans _ _ _ (Derives.andR hd1) (Derives.andR hd2)))
  have hn := le_trans _ _ _ (Derives.impE (weak0 (cap_mono B B n a))
    (Derives.andI (weak0 (refl_source B)) (Derives.andL h9))) (capHost q2 a B hB ha hq2)
  have hl := le_trans _ _ _ (Derives.impE (weak0 (cap_mono B B L (succT (lenT l))))
    (Derives.andI (weak0 (refl_source B)) (Derives.andR h9)))
    (le_trans _ _ _ (Derives.impE (weak0 (capGrow_at l a B)) (Derives.andI hB ha)) (Derives.andL hd2))
  have hOne : Derives [H] (.not (.eq C1 C0)) := weak0 (succ_ne_zero_obj C0)
  exact Derives.impE (weak0 (fourSumGrow_source C1 C1 q2 a B P T n L))
    (Derives.andI hB (Derives.andI ha (Derives.andI hq2 (Derives.andI hOne (Derives.andI hOne
      (Derives.andI hP (Derives.andI hT (Derives.andI hn hl))))))))

-- Literal positive all-ones fixed overhead carrier (standard k only).
def fixedOnes {m : Nat} : Nat → Term m
  | 0=>C0
  | k+1=>succT (mulT C2 (fixedOnes k))
def numeral {m : Nat} : Nat → Term m
  | 0=>C0
  | k+1=>succT (numeral k)

theorem fixedOnes_len {m : Nat} (k : Nat) :
    Derives [] (.eq (lenT (fixedOnes k : Term m)) (numeral k)) := by
  induction k with
  | zero=> exact len_zero_obj
  | succ k ih=>
    have h0 : Derives [] (.not (.eq (fixedOnes (k+1) : Term m) C0)) := succ_ne_zero_obj _
    have h1 := Derives.impE (len_half_obj (fixedOnes (k+1) : Term m)) h0
    have h2 : Derives [] (.eq (mspT (fixedOnes (k+1) : Term m) C1) (fixedOnes k)) :=
      digit_half_at true _ _ (Derives.eqRefl _)
    exact eq_trans_obj h1 (eq_trans_obj (unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ h2)) (unary_congr_obj .succ _ _ ih))

theorem fixedOnes_positive {m : Nat} (k : Nat) (hk : 0<k) :
    Derives [] (.not (.eq (fixedOnes k : Term m) C0)) := by
  cases k with
  | zero=>omega
  | succ k=>exact succ_ne_zero_obj _

theorem fixedFactor {m : Nat} {Γ : List (Form m)} (k : Nat) (a B : Term m)
    (hB : Derives Γ (.le C1 B)) (ha : Derives Γ (.le C2 a)) :
    Derives Γ (.le (capT B (numeral k)) (cappedT (fixedOnes k) a B)) := by
  have hG := Derives.impE (weak0 (capGrow_at (fixedOnes k) a B)) (Derives.andI hB ha)
  have hl : Derives Γ (.eq (succT (lenT (fixedOnes k))) (succT (numeral k))) :=
    unary_congr_obj .succ _ _ (weak0 (fixedOnes_len k))
  have hG' := replace_le_left (capValue_congr B _ _ hl) hG
  have hk : Derives Γ (.le (numeral k : Term m) (succT (numeral k))) :=
    mono_apply (numeral k) (numeral k) (weak0 (refl_source _))
  exact le_trans _ _ _ (Derives.impE (weak0 (cap_mono B B (numeral k) (succT (numeral k))))
    (Derives.andI (weak0 (refl_source B)) hk)) hG'

def commonHead {m : Nat} (r q l c P b T a B n L : Term m) : Form m :=
  .and (.eq (cappedT r c P) P)
    (.and (.eq (cappedT q b T) T)
      (.and (.not (.eq q C0))
        (.and (.le C1 P) (.and (.le P B)
          (.and (.le C1 T) (.and (.le T B)
            (.and (.le c a) (.and (.le b a) (.and (.le C2 a)
              (.and (.le n a) (.le L (succT (lenT l)))))))))))))

def newCarrier {m : Nat} (k : Nat) (r q l : Term m) : Term m :=
  joinClock (repeatClock k (coreClockExact r q l)) (fixedOnes k)
def newMarked {m : Nat} (k : Nat) (r q l : Term m) : Term m :=
  markedDegree (newCarrier k r q l)

theorem corePositive {m : Nat} {Γ : List (Form m)} (r q l : Term m) :
    Derives Γ (.not (.eq (coreClockExact r q l) C0)) :=
  join_positive _ C1 (weak0 (succ_ne_zero_obj C0))

theorem newCarrierPositive {m : Nat} {Γ : List (Form m)} (k : Nat) (hk : 0<k) (r q l : Term m) :
    Derives Γ (.not (.eq (newCarrier k r q l) C0)) :=
  join_positive _ _ (weak0 (fixedOnes_positive k hk))

def wrapHead {m : Nat} (k : Nat) (r q l c P b T a B n L S : Term m) : Form m :=
  .and (commonHead r q l c P b T a B n L)
    (.and (.le C1 S) (.and (.le S B)
      (.le S (capT B (mulT (boundedPow B (addT (addT P T) (addT n L)) k) (numeral k))))))

def wrapResult {m : Nat} (k : Nat) (r q l a S : Term m) : Form m :=
  .and (.eq (cappedT (mspT (newMarked k r q l) C1) a S) S)
    (.and (.eq (succT (newMarked k r q l)) (smashT (newMarked k r q l) C1))
      (.and (.eq (lenT (newMarked k r q l)) (succT (lenT (newCarrier k r q l))))
        (.not (.eq (mspT (newMarked k r q l) C1) C0))))

theorem wrapEndpoint_source {m : Nat} (k : Nat) (hk : 0<k) (r q l c P b T a B n L S : Term m) :
    Derives [] (.imp (wrapHead k r q l c P b T a B n L S) (wrapResult k r q l a S)) := by
  apply Derives.impI
  let H := wrapHead k r q l c P b T a B n L S
  have h : Derives [H] H := Derives.hyp (by simp)
  have hC : Derives [H] (commonHead r q l c P b T a B n L) := Derives.andL h
  have hn := Derives.andR h
  have h0 := Derives.andR hC
  have h1 := Derives.andR h0
  have h2 := Derives.andR h1
  have h3 := Derives.andR h2
  have h4 := Derives.andR h3
  have h5 := Derives.andR h4
  have h6 := Derives.andR h5
  have h7 := Derives.andR h6
  have h8 := Derives.andR h7
  have hB := le_trans _ _ _ (Derives.andL h2) (Derives.andL h3)
  have ha := Derives.andL h8
  let u : Term m := fixedOnes k
  let core := coreClockExact r q l
  let x := addT (addT P T) (addT n L)
  have hCommon : Derives [H] (.le (capT B x) (cappedT core a B)) :=
    Derives.impE (weak0 (commonBound_source r q l c P b T a B n L)) hC
  have hFactor := fixedFactor k a B hB ha
  have hCap : Derives [H] (.eq (cappedT (newCarrier k r q l) a S) S) :=
    Derives.impE (weak0 (fixedOverhead_source k core u a B x (numeral k) S))
      (Derives.andI hB (Derives.andI (corePositive r q l) (Derives.andI (weak0 (fixedOnes_positive k hk))
        (Derives.andI hCommon (Derives.andI hFactor hn)))))
  have hMarked := eq_trans_obj (weak0 (marked_cap (newCarrier k r q l) a S)) hCap
  have hq : Derives [H] (.not (.eq (newCarrier k r q l) C0)) := newCarrierPositive k hk r q l
  have hPayload : Derives [H] (.not (.eq (mspT (newMarked k r q l) C1) C0)) := by
    apply Derives.notI
    have he : Derives (.eq (mspT (newMarked k r q l) C1) C0::[H]) (.eq (mspT (newMarked k r q l) C1) C0) := Derives.hyp (by simp)
    have h1 := eq_trans_obj (eq_symm_object (weak0 (marked_half (newCarrier k r q l)))) he
    have h2 := eq_trans_obj (eq_symm_object (Derives.andL (weak0 (onesShape_at (newCarrier k r q l))))) (eq_trans_obj (unary_congr_obj .len _ _ h1) (weak0 len_zero_obj))
    -- h2 orientation requires the length equality in its forward direction;
    -- use the actual equality to transport zero back to the carrier.
    exact Derives.notE (wcons _ hq) (len_zero_back _ h2)
  exact Derives.andI hMarked (Derives.andI (weak0 (marked_shape _)) (Derives.andI (weak0 (marked_len _)) hPayload))

-- Exact source length of all concrete joined carriers (right associated
-- arithmetic expression, no general meta size assumption).
theorem joinLen_at {m : Nat} (q p : Term m) : Derives [] (joinLenF q p) := by
  have h := reopen_first _ joinLen_paid
  change Derives [] (joinLenF (.var 0 : Term 2) (.var 1)) at h
  have hs := Derives.sub (Fin.cases q (fun _=>p)) h
  rw [joinLen_sub] at hs; exact hs

theorem lenOne {m : Nat} : Derives [] (.eq (lenT (C1:Term m)) C1) := by
  have hhalf : Derives [] (.eq (mspT (C1:Term m) C1) C0) :=
    digit_half_at true C1 C0 (unary_congr_obj .succ _ _ (eq_symm_object (mul_zero_obj C2)))
  have hl := Derives.impE (len_half_obj (C1:Term m)) (succ_ne_zero_obj C0)
  exact eq_trans_obj hl (unary_congr_obj .succ _ _ (eq_trans_obj (unary_congr_obj .len _ _ hhalf) len_zero_obj))

def coreLen {m : Nat} (r q l : Term m) : Term m :=
  addT C1 (addT C1 (addT (addT (lenT q) (lenT r)) (lenT l)))

theorem coreLen_source {m : Nat} (r q l : Term m) :
    Derives [] (.imp (.not (.eq q C0)) (.eq (lenT (coreClockExact r q l)) (coreLen r q l))) := by
  apply Derives.impI
  let H : Form m := .not (.eq q C0)
  have h : Derives [H] H := Derives.hyp (by simp)
  let q1 := joinClock r q
  let q2 := joinClock l q1
  let q3 := joinClock q2 C1
  have h1 := Derives.impE (weak0 (joinLen_at r q)) h
  have h2 := Derives.impE (weak0 (joinLen_at l q1)) (join_positive r q h)
  have hOne : Derives [H] (.not (.eq C1 C0)) := weak0 (succ_ne_zero_obj C0)
  have h3 := Derives.impE (weak0 (joinLen_at q2 C1)) hOne
  have h4 := Derives.impE (weak0 (joinLen_at q3 C1)) hOne
  have h12 := eq_trans_obj h2 (binary_congr_left .add _ _ (lenT l) h1)
  have h23 := eq_trans_obj h3 (eq_trans_obj (binary_congr_left .add _ _ (lenT q2) (weak0 lenOne)) (binary_congr_right .add C1 _ _ h12))
  exact eq_trans_obj h4 (eq_trans_obj (binary_congr_left .add _ _ (lenT q3) (weak0 lenOne)) (binary_congr_right .add C1 _ _ h23))

theorem fixedLenMul_congr {m : Nat} {Γ : List (Form m)} (k : Nat) (x y : Term m)
    (h : Derives Γ (.eq x y)) : Derives Γ (.eq (fixedLenMul k x) (fixedLenMul k y)) := by
  induction k with
  | zero=> exact Derives.eqRefl _
  | succ k ih=>
    exact eq_trans_obj (binary_congr_left .add x y (fixedLenMul k x) h)
      (binary_congr_right .add y _ _ ih)

def wrapperLen {m : Nat} (k : Nat) (r q l : Term m) : Term m :=
  addT (numeral k) (fixedLenMul k (coreLen r q l))
theorem wrapperLen_source {m : Nat} (k : Nat) (hk : 0<k) (r q l : Term m) :
    Derives [] (.imp (.not (.eq q C0))
      (.eq (lenT (newMarked k r q l)) (succT (wrapperLen k r q l)))) := by
  apply Derives.impI
  let H : Form m := .not (.eq q C0)
  have h : Derives [H] H := Derives.hyp (by simp)
  let core := coreClockExact r q l
  let rep := repeatClock k core
  have hCore := Derives.impE (weak0 (coreLen_source r q l)) h
  have hRep := Derives.impE (weak0 (repeatLen_source k core)) (corePositive r q l : Derives [H] _)
  have hJoin := Derives.impE (weak0 (joinLen_at rep (fixedOnes k))) (weak0 (fixedOnes_positive k hk) : Derives [H] _)
  have h1 := eq_trans_obj hJoin (binary_congr_left .add _ _ (lenT rep) (weak0 (fixedOnes_len k)))
  have h2 := eq_trans_obj hRep (fixedLenMul_congr k _ _ hCore)
  have h3 := eq_trans_obj h1 (binary_congr_right .add (numeral k) _ _ h2)
  exact eq_trans_obj (weak0 (marked_len (newCarrier k r q l))) (unary_congr_obj .succ _ _ h3)

-- Primitive arithmetic order reconciliation for exact historical overhead
-- C * cappedPower and d'=C(d+j+L+3), not merely standard commutativity.
def addSuccLeftF {m : Nat} (a b : Term m) : Form m :=
  .eq (addT (succT a) b) (succT (addT a b))
def addSuccLeftO : OpenFormula 2 :=
  .eq (addT (succT (.var 1)) (.var 0)) (succT (addT (.var 1) (.var 0)))
theorem addSuccLeftO_base : BaseOpen addSuccLeftO :=
  BaseOpen.eq (baseAdd (BaseTerm.succ _ (fun _=>BaseTerm.var _)) (BaseTerm.var _))
    (BaseTerm.succ _ (fun _=>baseAdd (BaseTerm.var _) (BaseTerm.var _)))
theorem addSuccLeft_base {m : Nat} (a : Term m) : Derives [] (addSuccLeftF a C0) :=
  eq_trans_obj (add_zero_obj (succT a)) (eq_symm_object (unary_congr_obj .succ _ _ (add_zero_obj a)))
theorem addSuccLeft_step {m : Nat} (a b : Term m) :
    Derives [] (.imp (addSuccLeftF a b) (addSuccLeftF a (succT b))) := by
  apply Derives.impI
  let Γ := [addSuccLeftF a b]
  have h : Derives Γ (addSuccLeftF a b) := Derives.hyp (by simp [Γ])
  exact eq_trans_obj (weak0 (add_succ_obj (succT a) b))
    (eq_trans_obj (unary_congr_obj .succ _ _ h)
      (eq_symm_object (unary_congr_obj .succ _ _ (weak0 (add_succ_obj a b)))))
theorem addSuccLeft_closed : Derives [] (.all (embedOpen addSuccLeftO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addSuccLeftO addSuccLeftO_base)) ?_) ?_
  · simpa only [pindBase,addSuccLeftO,addSuccLeftF,embedOpen,instanceOf,subst,subst_binary,subst_succT,substTerm,plug,addT]
      using addSuccLeft_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [addSuccLeftO,addSuccLeftF,embedOpen,sindStep,subst,subst_binary,subst_succT,substTerm,addT]
      using addSuccLeft_step (.var 1 : Term 2) (.var 0)
theorem addSuccLeft_at {m : Nat} (a b : Term m) : Derives [] (addSuccLeftF a b) := by
  have h := reopen_first _ addSuccLeft_closed
  change Derives [] (addSuccLeftF (.var 1 : Term 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases b (fun _=>a)) h
  simpa only [List.map_nil,addSuccLeftF,subst,subst_binary,subst_succT,substTerm,addT] using hs
def addCommF {m : Nat} (a b : Term m) : Form m := .eq (addT a b) (addT b a)
def addCommO : OpenFormula 2 :=
  .eq (addT (.var 1) (.var 0)) (addT (.var 0) (.var 1))
theorem addCommO_base : BaseOpen addCommO :=
  BaseOpen.eq (baseAdd (BaseTerm.var _) (BaseTerm.var _)) (baseAdd (BaseTerm.var _) (BaseTerm.var _))
theorem addComm_base {m : Nat} (a : Term m) : Derives [] (addCommF a C0) :=
  eq_trans_obj (add_zero_obj a) (eq_symm_object (Derives.andL (numArith_at a)))
theorem addComm_step {m : Nat} (a b : Term m) :
    Derives [] (.imp (addCommF a b) (addCommF a (succT b))) := by
  apply Derives.impI
  let Γ := [addCommF a b]
  have h : Derives Γ (addCommF a b) := Derives.hyp (by simp [Γ])
  exact eq_trans_obj (weak0 (add_succ_obj a b))
    (eq_trans_obj (unary_congr_obj .succ _ _ h) (eq_symm_object (weak0 (addSuccLeft_at b a))))
theorem addComm_closed : Derives [] (.all (embedOpen addCommO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addCommO addCommO_base)) ?_) ?_
  · simpa only [pindBase,addCommO,addCommF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,addT]
      using addComm_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [addCommO,addCommF,embedOpen,sindStep,subst,subst_binary,substTerm,addT]
      using addComm_step (.var 1 : Term 2) (.var 0)
theorem addComm_at {m : Nat} (a b : Term m) : Derives [] (addCommF a b) := by
  have h := reopen_first _ addComm_closed
  change Derives [] (addCommF (.var 1 : Term 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases b (fun _=>a)) h
  simpa only [List.map_nil,addCommF,subst,subst_binary,substTerm,addT] using hs

def mulSuccLeftF {m : Nat} (a b : Term m) : Form m :=
  .eq (mulT (succT a) b) (addT (mulT a b) b)
def mulSuccLeftO : OpenFormula 2 :=
  .eq (mulT (succT (.var 1)) (.var 0)) (addT (mulT (.var 1) (.var 0)) (.var 0))
theorem mulSuccLeftO_base : BaseOpen mulSuccLeftO :=
  BaseOpen.eq (baseMul (BaseTerm.succ _ (fun _=>BaseTerm.var _)) (BaseTerm.var _))
    (baseAdd (baseMul (BaseTerm.var _) (BaseTerm.var _)) (BaseTerm.var _))
theorem mulSuccLeft_base {m : Nat} (a : Term m) : Derives [] (mulSuccLeftF a C0) :=
  eq_trans_obj (mul_zero_obj (succT a))
    (eq_symm_object (eq_trans_obj (add_zero_obj (mulT a C0)) (mul_zero_obj a)))
theorem mulSuccLeft_step {m : Nat} (a b : Term m) :
    Derives [] (.imp (mulSuccLeftF a b) (mulSuccLeftF a (succT b))) := by
  apply Derives.impI
  let Γ := [mulSuccLeftF a b]
  have ih : Derives Γ (mulSuccLeftF a b) := Derives.hyp (by simp [Γ])
  let p := mulT a b
  have h1 : Derives Γ (.eq (mulT (succT a) (succT b)) (addT (mulT (succT a) b) (succT a))) :=
    weak0 (mul_succ_obj (succT a) b)
  have h2 := binary_congr_left .add _ _ (succT a) ih
  have h3 : Derives Γ (.eq (addT (addT p b) (succT a)) (succT (addT (addT p b) a))) := weak0 (add_succ_obj _ _)
  have h4 : Derives Γ (addAssocF p b a) := weak0 (addAssoc_at _ _ _)
  have h5 := binary_congr_right .add p _ _ (weak0 (addComm_at b a) : Derives Γ _)
  have h6 : Derives Γ (addAssocF p a b) := weak0 (addAssoc_at _ _ _)
  have h7 := unary_congr_obj .succ _ _ (eq_trans_obj h4 (eq_trans_obj h5 (eq_symm_object h6)))
  have h8 := eq_symm_object (weak0 (add_succ_obj (addT p a) b) : Derives Γ _)
  have h9 := binary_congr_left .add _ _ (succT b) (eq_symm_object (weak0 (mul_succ_obj a b) : Derives Γ _))
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 (eq_trans_obj h7 (eq_trans_obj h8 h9))))
theorem mulSuccLeft_closed : Derives [] (.all (embedOpen mulSuccLeftO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulSuccLeftO mulSuccLeftO_base)) ?_) ?_
  · simpa only [pindBase,mulSuccLeftO,mulSuccLeftF,embedOpen,instanceOf,subst,subst_binary,subst_succT,substTerm,plug,addT,mulT]
      using mulSuccLeft_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [mulSuccLeftO,mulSuccLeftF,embedOpen,sindStep,subst,subst_binary,subst_succT,substTerm,addT,mulT]
      using mulSuccLeft_step (.var 1 : Term 2) (.var 0)
theorem mulSuccLeft_at {m : Nat} (a b : Term m) : Derives [] (mulSuccLeftF a b) := by
  have h := reopen_first _ mulSuccLeft_closed
  change Derives [] (mulSuccLeftF (.var 1 : Term 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases b (fun _=>a)) h
  simpa only [List.map_nil,mulSuccLeftF,subst,subst_binary,subst_succT,substTerm,addT,mulT] using hs
def mulCommF {m : Nat} (a b : Term m) : Form m := .eq (mulT a b) (mulT b a)
def mulCommO : OpenFormula 2 := .eq (mulT (.var 1) (.var 0)) (mulT (.var 0) (.var 1))
theorem mulCommO_base : BaseOpen mulCommO :=
  BaseOpen.eq (baseMul (BaseTerm.var _) (BaseTerm.var _)) (baseMul (BaseTerm.var _) (BaseTerm.var _))
theorem mulComm_base {m : Nat} (a : Term m) : Derives [] (mulCommF a C0) :=
  eq_trans_obj (mul_zero_obj a) (eq_symm_object (Derives.andL (Derives.andR (numArith_at a))))
theorem mulComm_step {m : Nat} (a b : Term m) :
    Derives [] (.imp (mulCommF a b) (mulCommF a (succT b))) := by
  apply Derives.impI
  let Γ := [mulCommF a b]
  have h : Derives Γ (mulCommF a b) := Derives.hyp (by simp [Γ])
  exact eq_trans_obj (weak0 (mul_succ_obj a b))
    (eq_trans_obj (binary_congr_left .add _ _ a h) (eq_symm_object (weak0 (mulSuccLeft_at b a))))
theorem mulComm_closed : Derives [] (.all (embedOpen mulCommO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulCommO mulCommO_base)) ?_) ?_
  · simpa only [pindBase,mulCommO,mulCommF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,mulT]
      using mulComm_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [mulCommO,mulCommF,embedOpen,sindStep,subst,subst_binary,substTerm,mulT]
      using mulComm_step (.var 1 : Term 2) (.var 0)
theorem mulComm_at {m : Nat} (a b : Term m) : Derives [] (mulCommF a b) := by
  have h := reopen_first _ mulComm_closed
  change Derives [] (mulCommF (.var 1 : Term 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases b (fun _=>a)) h
  simpa only [List.map_nil,mulCommF,subst,subst_binary,substTerm,mulT] using hs

-- Exact ROOT2151 coefficient order m*capPower instead of reversed product.
def wrapHeadLeft {m : Nat} (k : Nat) (r q l c P b T a B n L S : Term m) : Form m :=
  .and (commonHead r q l c P b T a B n L)
    (.and (.le C1 S) (.and (.le S B)
      (.le S (capT B (mulT (numeral k) (boundedPow B (addT (addT P T) (addT n L)) k))))))

theorem wrapEndpointLeft_source {m : Nat} (k : Nat) (hk : 0<k) (r q l c P b T a B n L S : Term m) :
    Derives [] (.imp (wrapHeadLeft k r q l c P b T a B n L S) (wrapResult k r q l a S)) := by
  apply Derives.impI
  let H := wrapHeadLeft k r q l c P b T a B n L S
  have h : Derives [H] H := Derives.hyp (by simp)
  let x := addT (addT P T) (addT n L)
  have hc : Derives [H] (.eq (mulT (numeral k) (boundedPow B x k)) (mulT (boundedPow B x k) (numeral k))) :=
    weak0 (mulComm_at _ _)
  have hp := replace_le_right (capValue_congr B _ _ hc) (Derives.andR (Derives.andR (Derives.andR h)))
  exact Derives.impE (weak0 (wrapEndpoint_source k hk r q l c P b T a B n L S))
    (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h))
      (Derives.andI (Derives.andL (Derives.andR (Derives.andR h))) hp)))

theorem addOneLeft {m : Nat} (x : Term m) : Derives [] (.eq (addT C1 x) (succT x)) :=
  eq_trans_obj (addSuccLeft_at C0 x) (unary_congr_obj .succ _ _ (Derives.andL (numArith_at x)))

theorem coreLenExact {m : Nat} (r q l : Term m) :
    Derives [] (.eq (coreLen r q l) (succT (succT (addT (addT (lenT q) (lenT r)) (lenT l))))) := by
  let x := addT (addT (lenT q) (lenT r)) (lenT l)
  exact eq_trans_obj (addOneLeft (addT C1 x)) (unary_congr_obj .succ _ _ (addOneLeft x))

theorem fixedLenMul_exact {m : Nat} (k : Nat) (t : Term m) :
    Derives [] (.eq (fixedLenMul k t) (mulT t (numeral k))) := by
  induction k with
  | zero=>exact eq_symm_object (mul_zero_obj t)
  | succ k ih=>
    have h1 := binary_congr_right .add t _ _ ih
    have h2 := addComm_at t (mulT t (numeral k))
    have h3 := eq_symm_object (mul_succ_obj t (numeral k))
    exact eq_trans_obj h1 (eq_trans_obj h2 h3)

theorem addThree {m : Nat} (x : Term m) : Derives [] (.eq (addT x (numeral 3)) (succT (succT (succT x)))) := by
  have h0 := add_zero_obj x
  have h1 := eq_trans_obj (add_succ_obj x C0) (unary_congr_obj .succ _ _ h0)
  have h2 := eq_trans_obj (add_succ_obj x C1) (unary_congr_obj .succ _ _ h1)
  exact eq_trans_obj (add_succ_obj x C2) (unary_congr_obj .succ _ _ h2)

def conventionalDegree {m : Nat} (k : Nat) (r q l : Term m) : Term m :=
  mulT (numeral k) (addT (addT (addT (lenT q) (lenT r)) (lenT l)) (numeral 3))

theorem wrapperLenExact {m : Nat} (k : Nat) (r q l : Term m) :
    Derives [] (.eq (wrapperLen k r q l) (conventionalDegree k r q l)) := by
  let x := addT (addT (lenT q) (lenT r)) (lenT l)
  let core := coreLen r q l
  let c : Term m := numeral k
  have h1 := binary_congr_right .add c _ _ (fixedLenMul_exact k core)
  have h2 := binary_congr_right .add c _ _ (mulComm_at core c)
  have h3 := addComm_at c (mulT c core)
  have h4 := eq_symm_object (mul_succ_obj c core)
  have h5 := binary_congr_right .mul c _ _ (unary_congr_obj .succ _ _ (coreLenExact r q l))
  have h6 := binary_congr_right .mul c _ _ (eq_symm_object (addThree x))
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 (eq_trans_obj h4 (eq_trans_obj h5 h6))))

theorem markedConventionalLen_source {m : Nat} (k : Nat) (hk : 0<k) (r q l : Term m) :
    Derives [] (.imp (.not (.eq q C0))
      (.eq (lenT (newMarked k r q l)) (succT (conventionalDegree k r q l)))) := by
  apply Derives.impI
  have h : Derives [.not (.eq q C0)] (.not (.eq q C0)) := Derives.hyp (by simp)
  exact eq_trans_obj (Derives.impE (weak0 (wrapperLen_source k hk r q l)) h)
    (unary_congr_obj .succ _ _ (weak0 (wrapperLenExact k r q l)))

theorem archived_wrapEndpoint (k : Nat) (hk : 0<k) : Archived.PrintedProvable (Archived.closeAll
    (.imp (wrapHeadLeft k (.var 0 : Term 12) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
      (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11))
      (wrapResult k (.var 0) (.var 1) (.var 2) (.var 7) (.var 11)))) :=
  exact_archived_transfer _ (wrapEndpointLeft_source k hk _ _ _ _ _ _ _ _ _ _ _ _)
theorem archived_markedConventionalLen (k : Nat) (hk : 0<k) :
    Archived.PrintedProvable (Archived.closeAll (.imp (.not (.eq (.var 1 : Term 3) C0))
      (.eq (lenT (newMarked k (.var 0) (.var 1) (.var 2))) (succT (conventionalDegree k (.var 0) (.var 1) (.var 2)))))) :=
  exact_archived_transfer _ (markedConventionalLen_source k hk _ _ _)

#print axioms pred_zero
#print axioms predEven_guarded
#print axioms pred_odd
#print axioms predGood_half
#print axioms predGood_paid
#print axioms archived_predGood
#print axioms ones_succ
#print axioms ones_half
#print axioms onesShape_paid
#print axioms archived_onesShape
#print axioms onesSelf_shape
#print axioms onesCap_paid
#print axioms archived_onesCap
#print axioms marked_half
#print axioms marked_len
#print axioms marked_shape
#print axioms marked_cap
#print axioms cappedPositive
#print axioms joinDominates
#print axioms capHost
#print axioms commonBound_source
#print axioms fixedOnes_len
#print axioms fixedFactor
#print axioms wrapEndpoint_source
#print axioms coreLen_source
#print axioms fixedLenMul_congr
#print axioms wrapperLen_source
#print axioms addSuccLeft_closed
#print axioms addComm_closed
#print axioms mulSuccLeft_closed
#print axioms mulComm_closed
#print axioms wrapEndpointLeft_source
#print axioms fixedLenMul_exact
#print axioms wrapperLenExact
#print axioms markedConventionalLen_source
#print axioms archived_wrapEndpoint
#print axioms archived_markedConventionalLen
end
end D2170
