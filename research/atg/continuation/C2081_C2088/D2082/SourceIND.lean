namespace D2082
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074
noncomputable section

-- This is intentionally in the source-faithful IND extension, not the
-- historical smaller Ax. The induction formula uses only primitive L.
def twoCancelOpen : OpenFormula 1 := .imp (.eq (mulT C2 (.var 0)) C0) (.eq (.var 0) C0)

theorem twoCancelOpen_source : BaseOpen twoCancelOpen := by
  unfold twoCancelOpen mulT binary C2 C1 C0
  apply BaseOpen.imp
  · apply BaseOpen.eq
    · apply BaseTerm.mul
      intro j; cases j using Fin.cases with
      | zero => apply BaseTerm.succ; intro k; apply BaseTerm.succ; intro l; apply BaseTerm.zero
      | succ j => exact BaseTerm.var _
    · exact BaseTerm.zero _
  · exact BaseOpen.eq (BaseTerm.var _) (BaseTerm.zero _)

-- Actual base axiom x+S(S0)=S(Sx) and actual equality replacement.
theorem add_two_obj {n : Nat} (a : Term n) : Derives [] (.eq (addT a C2) (succT (succT a))) := by
  have h1 := add_succ_obj a C1
  have h2 := add_succ_obj a C0
  have h3 := eq_trans_obj h2 (unary_congr_obj .succ _ _ (add_zero_obj a))
  exact eq_trans_obj h1 (unary_congr_obj .succ _ _ h3)

theorem double_succ_obj {n : Nat} (a : Term n) :
    Derives [] (.eq (mulT C2 (succT a)) (succT (succT (mulT C2 a)))) :=
    eq_trans_obj (mul_succ_obj C2 a) (add_two_obj (mulT C2 a))

-- Two-cancellation successor step, independent of induction hypothesis.
theorem two_cancel_succ {n : Nat} (a : Term n) :
    Derives [] (.imp (.eq (mulT C2 (succT a)) C0) (.eq (succT a) C0)) := by
  apply Derives.impI
  have he : Derives [.eq (mulT C2 (succT a)) C0] (.eq (mulT C2 (succT a)) C0) := Derives.hyp (by simp)
  have hd : Derives [.eq (mulT C2 (succT a)) C0] (.eq (mulT C2 (succT a)) (succT (succT (mulT C2 a)))) := Derives.weak (by simp) (double_succ_obj a)
  have hbad := eq_trans_obj (eq_symm_object hd) he
  exact Derives.falseE (Derives.notE (Derives.weak (by simp) (succ_ne_zero_obj (succT (mulT C2 a)))) hbad)

-- Open successor induction from source Definition 2.1; no arbitrary added
-- arithmetic truth, ordinary object derivation of full cancellation.
theorem two_cancel_base : Derives [] (pindBase twoCancelOpen) := by
  apply Derives.impI
  have hs : subst (plug (z : Term 0)) (embedOpen (.eq (.var 0) (C0:Term 1))) = (.eq (C0:Term 0) C0) := by
    simp only [embedOpen,subst,subst_const_zero,substTerm,plug]; rfl
  rw [hs]; exact Derives.eqRefl _

theorem two_cancel_step : Derives [] (.all (.imp (embedOpen twoCancelOpen) (sindStep twoCancelOpen))) := by
  apply Derives.allI; apply Derives.impI
  have h : Derives [] (.imp (.eq (mulT C2 (succT (.var 0 : Term 1))) C0) (.eq (succT (.var 0)) C0)) := two_cancel_succ _
  have hs : sindStep twoCancelOpen = .imp (.eq (mulT C2 (succT (.var 0 : Term 1))) C0) (.eq (succT (.var 0)) C0) := by
    unfold sindStep twoCancelOpen
    simp only [embedOpen,subst,mulT,subst_binary,subst_c2,subst_const_zero,substTerm]
    rfl
  rw [hs]; exact Derives.weak (by simp) h

theorem two_cancel_closed : Derives [] (.all (embedOpen twoCancelOpen)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction twoCancelOpen twoCancelOpen_source)) two_cancel_base) two_cancel_step

theorem two_cancel_source : Derives [] twoCancel := by
  have hu := Derives.sub (Fin.elim0 : Sub 0 1) two_cancel_closed
  have he := Derives.allE (.var 0) hu
  have hterm : instanceOf (subst (liftSub (Fin.elim0 : Sub 0 1)) (embedOpen twoCancelOpen)) (.var 0) = twoCancel := by
    unfold instanceOf twoCancelOpen twoCancel
    simp only [embedOpen,subst,mulT,subst_binary,subst_c2,subst_const_zero,substTerm]
    rfl
  simpa only [List.map_nil,subst,hterm] using he

-- The already constructed exact paid msp-zero proof now closes in the
-- source-faithful extension, since its only actual proof input is supplied.
theorem actual_paid_msp_zero_source : Derives [] (.all (embedOpen paidMspZero)) := paid_msp_zero two_cancel_source

-- Pay-index bit-zero theorem in the distinct source-IND extension.
theorem paid_msp_zero_at_source {n : Nat} (t : Term n) :
    Derives [] (.eq (mspT C0 (lenT t)) C0) := by
  let s : Sub 0 n := Fin.elim0
  have hs := Derives.sub s actual_paid_msp_zero_source
  have he := Derives.allE t hs
  have hterm : instanceOf (subst (liftSub s) (embedOpen paidMspZero)) t =
      .eq (mspT C0 (lenT t)) C0 := by
    unfold instanceOf paidMspZero
    simp only [embedOpen,subst,mspT,subst_binary,subst_lenT,subst_const_zero,substTerm]
    rfl
  simpa only [List.map_nil,subst,hterm] using he

theorem bit_zero_ground_at {n : Nat} : Derives [] (.eq (unary bit0Code (C0:Term n)) C0) := by
  have hh : Derives [] (.eq (unary bit0Code (C0:Term 1)) C0) := by rw [←appY_unary]; exact bit_zero_obj
  have hs := Derives.sub (fun _=>(C0:Term n)) hh
  simpa only [List.map_nil,subst,subst_unary,subst_const_zero] using hs

theorem paid_bit_zero_source {n : Nat} (t : Term n) : Derives [] (.eq (bitT C0 (lenT t)) C0) :=
  eq_trans_obj (unary_congr_obj bit0Code _ _ (paid_msp_zero_at_source t)) bit_zero_ground_at

-- Actual complete lessScan digit recurrences from previously proved Boolean PIND.
theorem less_guard_source : Derives [] (.le (appStep lessStep (appY lessScan (.var 0)) (.var 0)) C1) :=
  bool_to_bound _ (Derives.impE (z_step_boolean_at lessStep less_step_boolean) less_scan_value_boolean)

theorem less_even_source : Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY lessScan (mul two (.var 0))) (appStep lessStep (appY lessScan (.var 0)) (.var 0)))) := by
  let b : Code 3 := .compose C1
  have hg : Derives [] (.le (appStep lessStep (appY lessScan (.var 0)) (.var 0)) (appY b (mul two (.var 0)))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) less_guard_source
  have ha : Derives [] (embedOpen (.imp
    (.and (.not (.eq (.var 0) z)) (.le (appStep lessStep (appY lessScan (.var 0)) (.var 0)) (appY b (mul two (.var 0)))))
    (.eq (appY lessScan (mul two (.var 0))) (appStep lessStep (appY lessScan (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) lessStep lessStep b _ (by simp [notationAxioms,lessScan,b,yVar])
  apply Derives.impI
  exact Derives.impE (Derives.weak (by simp) ha) (Derives.andI (Derives.hyp (by simp [embedOpen])) (Derives.weak (by simp) hg))

theorem less_odd_source : Derives [] (.eq (appY lessScan (succ (mul two (.var 0)))) (appStep lessStep (appY lessScan (.var 0)) (.var 0))) := by
  let b : Code 3 := .compose C1
  have hg : Derives [] (.le (appStep lessStep (appY lessScan (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0))))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) less_guard_source
  have ha : Derives [] (embedOpen (.imp
    (.le (appStep lessStep (appY lessScan (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0)))))
    (.eq (appY lessScan (succ (mul two (.var 0)))) (appStep lessStep (appY lessScan (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) lessStep lessStep b _ (by simp [notationAxioms,lessScan,b,yVar])
  exact Derives.impE ha hg

-- Actual selector output when both branches zero, for any genuine Boolean selector.
theorem choose_zero_obj {n : Nat} (a : Term n) (hb : Derives [] (boolForm a)) :
    Derives [] (.eq (chooseT a C0 C0) C0) := by
  apply Derives.orE hb
  · have he : Derives [.eq a C0] (.eq a C0) := Derives.hyp (by simp)
    exact eq_trans_obj (choose_congr _ _ _ _ _ _ he (Derives.eqRefl C0) (Derives.eqRefl C0))
      (Derives.weak (by simp) (choose_ground false false false))
  · have he : Derives [.eq a C1] (.eq a C1) := Derives.hyp (by simp)
    exact eq_trans_obj (choose_congr _ _ _ _ _ _ he (Derives.eqRefl C0) (Derives.eqRefl C0))
      (Derives.weak (by simp) (choose_ground true false false))

-- Original lessStep with prior and second argument zero; all retained
-- index bits of zero proved zero above, not semantic evaluator assumptions.
theorem less_step_zero_at {n : Nat} (p a : Term n) :
    Derives [] (.eq (quaternary lessStep C0 p a C0) C0) := by
  let t := chooseT (eqBitT (bitT (.var 2 : Term 4) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1)))) (.var 0) (bitT (.var 3) (lenT (.var 1)))
  let s : Sub 4 n := Fin.cases C0 (Fin.cases p (Fin.cases a (fun _=>C0)))
  have h0 : s 0=C0 := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=C0 := rfl
  have ht : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub s ht
  let c := eqBitT (bitT a (lenT p)) (bitT C0 (lenT p))
  have he : Derives [] (.eq (quaternary lessStep C0 p a C0) (chooseT c C0 (bitT C0 (lenT p)))) := by
    unfold lessStep quaternary
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,t,chooseT,eqBitT,bitT,negT,xorT,
      addT,mulT,succT,mspT,lenT,subst_binary,subst_unary,subst_const_zero,substTerm,h0,h1,h2,h3,c,s] using hs
  have hz := paid_bit_zero_source p
  have hh := choose_congr c C0 (bitT C0 (lenT p)) c C0 C0 (Derives.eqRefl _) (Derives.eqRefl _) hz
  exact eq_trans_obj he (eq_trans_obj hh (choose_zero_obj _ (bit_boolean _)))

def less0Scan {n : Nat} (p a : Term n) : Term n := ternary lessScan p a C0

theorem less0_congr {n : Nat} {Γ : List (Form n)} (p q a : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (less0Scan p a) (less0Scan q a)) := by
  let P : Form (n+1) := .eq (weaken (less0Scan p a)) (less0Scan (.var 0) (weaken a))
  have hp (t : Term n) : instanceOf P t = .eq (less0Scan p a) (less0Scan t a) := by
    unfold P instanceOf subst less0Scan
    rw [subst_weaken_term]
    -- left term may already be simplified by unfolding; exact congruence
    rw [subst_ternary,subst_weaken_term,subst_const_zero]
    rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

theorem less_step_prior_congr {n : Nat} {Γ : List (Form n)} (x y p a : Term n)
    (he : Derives Γ (.eq x y)) :
    Derives Γ (.eq (quaternary lessStep x p a C0) (quaternary lessStep y p a C0)) := by
  let P : Form (n+1) := .eq (weaken (quaternary lessStep x p a C0)) (quaternary lessStep (.var 0) (weaken p) (weaken a) C0)
  have hp (t : Term n) : instanceOf P t = .eq (quaternary lessStep x p a C0) (quaternary lessStep t p a C0) := by
    unfold P instanceOf subst; rw [subst_weaken_term,subst_quaternary,subst_weaken_term,subst_weaken_term,subst_const_zero]; rfl
  rw [←hp y]
  apply Derives.eqReplace P x y he
  rw [hp x]; exact Derives.eqRefl _

theorem less0_step_zero {n : Nat} {Γ : List (Form n)} (p a : Term n)
    (hp : Derives Γ (.eq (less0Scan p a) C0)) :
    Derives Γ (.eq (quaternary lessStep (less0Scan p a) p a C0) C0) :=
  eq_trans_obj (less_step_prior_congr _ _ _ _ hp) (Derives.weak (by simp) (less_step_zero_at p a))

-- Actual appY/appStep substitutions into the zero-specialized scan.
theorem less_args_Y {n : Nat} (p a : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>C0))) (appY lessScan t) =
      less0Scan (substTerm (Fin.cases p (Fin.cases a (fun _=>C0))) t) a := by
  unfold appY less0Scan ternary
  change Term.app lessScan _ = Term.app lessScan _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem less_args_step {n : Nat} (p a : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>C0))) (appStep lessStep t u) =
      quaternary lessStep (substTerm (Fin.cases p (Fin.cases a (fun _=>C0))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>C0))) u) a C0 := by
  unfold appStep quaternary
  change Term.app lessStep _ = Term.app lessStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem less0_zero {n : Nat} (a : Term n) : Derives [] (.eq (less0Scan C0 a) C0) := by
  have h : Derives [] (.eq (appY lessScan z) C0) := scanZ_zero_rec lessStep
  have hs := Derives.sub (Fin.cases (C0:Term n) (Fin.cases a (fun _=>C0))) h
  simpa only [List.map_nil,subst,less_args_Y,subst_zero_hist,subst_const_zero] using hs

theorem less0_even {n : Nat} (p a : Term n) : Derives []
    (.imp (.not (.eq p C0)) (.eq (less0Scan (mul two p) a) (quaternary lessStep (less0Scan p a) p a C0))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>C0))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s less_even_source
  simpa only [List.map_nil,subst,less_args_Y,less_args_step,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem less0_odd {n : Nat} (p a : Term n) : Derives []
    (.eq (less0Scan (succ (mul two p)) a) (quaternary lessStep (less0Scan p a) p a C0)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>C0))
  have h0 : s 0=p := rfl
  have hsuc (t : Term 3) : substTerm s (succ t) = succ (substTerm s t) := rfl
  have hs := Derives.sub s less_odd_source
  simpa only [List.map_nil,subst,less_args_Y,less_args_step,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

-- Complete paid lessScan zero-preservation PIND, in the source-IND extension.
theorem less0_half_step : Derives [] (.imp (.eq (less0Scan (ms (.var 0) one) (.var 1 : Term 2)) C0)
    (.eq (less0Scan (.var 0) (.var 1 : Term 2)) C0)) := by
  let y : Term 2 := .var 0
  let a : Term 2 := .var 1
  let p := ms y one
  let even := mul two p
  let odd := succ even
  let Γ : List (Form 2) := [.eq (less0Scan p a) C0]
  have hp : Derives Γ (.eq (less0Scan p a) C0) := Derives.hyp (by simp [Γ])
  have hv : Derives [] (.or (.eq y even) (.eq y odd)) := by
    simpa only [msT_eq,mulT_eq] using parity_obj y
  apply Derives.impI
  apply Derives.orE (Derives.weak (by simp) hv)
  · let Δ := (.eq y even)::Γ
    have he : Derives Δ (.eq y even) := Derives.hyp (by simp [Δ])
    have hm : Derives Δ (.or (.eq p C0) (.not (.eq p C0))) := Derives.weak (by simp) (em_obj _)
    apply Derives.orE hm
    · let E := (.eq p C0)::Δ
      have ht : Derives E (.eq p C0) := Derives.hyp (by simp [E])
      have hy : Derives E (.eq y even) := wcons _ he
      have hc : Derives E (.eq (mulT C2 p) (mulT C2 C0)) := binary_congr_right .mul C2 p C0 ht
      have h2 : Derives E (.eq even (mul two z)) := by simpa only [mulT_eq] using hc
      have h3 : Derives E (.eq (mul two z) z) := by
        simpa only [mulT_eq] using (Derives.weak (by simp) (mul_zero_obj (C2 : Term 2)) : Derives E (.eq (mulT C2 C0) C0))
      have hzero := eq_trans_obj hy (eq_trans_obj h2 h3)
      exact eq_trans_obj (less0_congr _ _ _ hzero) (Derives.weak (by simp) (less0_zero a))
    · let E := (.not (.eq p C0))::Δ
      have hn : Derives E (.not (.eq p C0)) := Derives.hyp (by simp [E])
      have hy : Derives E (.eq y even) := wcons _ he
      have hprev : Derives E (.eq (less0Scan p a) C0) := wcons _ (wcons _ hp)
      have hrec := Derives.impE (Derives.weak (by simp) (less0_even p a)) hn
      exact eq_trans_obj (less0_congr _ _ _ hy) (eq_trans_obj hrec (less0_step_zero _ _ hprev))
  · let Δ := (.eq y odd)::Γ
    have hy : Derives Δ (.eq y odd) := Derives.hyp (by simp [Δ])
    have hprev : Derives Δ (.eq (less0Scan p a) C0) := wcons _ hp
    exact eq_trans_obj (less0_congr _ _ _ hy) (eq_trans_obj (Derives.weak (by simp) (less0_odd p a)) (less0_step_zero _ _ hprev))

def less0Open : OpenFormula 2 := .eq (less0Scan (.var 0) (.var 1)) C0

theorem less0_pind_base : Derives [] (pindBase less0Open) := by
  have hh := less0_zero (.var 0 : Term 1)
  simpa only [pindBase,less0Open,embedOpen,instanceOf,subst,less0Scan,subst_ternary,subst_const_zero,substTerm,plug] using hh

theorem less0_pind_step : Derives [] (.all (.imp (pindParent less0Open) (embedOpen less0Open))) := by
  apply Derives.allI
  have he : pindParent less0Open = .eq (less0Scan (ms (.var 0) one) (.var 1 : Term 2)) C0 := by
    unfold pindParent less0Open less0Scan
    simp only [embedOpen,subst,subst_ternary,subst_const_zero,substTerm]; rfl
  rw [he]; exact less0_half_step

theorem less0_scan_source : Derives [] (.all (embedOpen less0Open)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction less0Open)) less0_pind_base) less0_pind_step

-- Exact original lessCode with second input zero, not a different comparator.
theorem lessZero_source : Derives [] lessZero := by
  let a : Term 1 := .var 0
  let clock := succT (addT a C0)
  have hs := Derives.allE clock less0_scan_source
  have ht : Derives [] (.eq (less0Scan clock a) C0) := by
    simpa only [instanceOf,less0Open,embedOpen,subst,less0Scan,subst_ternary,subst_const_zero,substTerm,plug] using hs
  let t : Term 2 := ternary lessScan (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1)
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  let s : Sub 2 1 := Fin.cases a (fun _=>C0)
  have hs' := Derives.sub s ha
  have hEq : Derives [] (.eq (lessT a C0) (less0Scan clock a)) := by
    have h0 : s 0=a := rfl
    have h1 : s 1=C0 := rfl
    have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
      simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using hs'
    have hterm : substTerm s t = less0Scan clock a := by
      unfold t less0Scan clock
      simp only [subst_ternary,subst_succT,addT,subst_binary,substTerm,h0,h1]
    rw [hterm] at hform
    exact hform
  exact eq_trans_obj hEq ht

-- Exactly the already archived printed ordinary-IND source instance.
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction ATG.PaperII.BinaryPrintedAxioms1072

def sourceTwoCancelL : LSharp 1 :=
  .imp (.eq (.mul (.succ (.succ .zero)) (.var 0)) .zero) (.eq (.var 0) .zero)

theorem printed_twoCancel_ordinary : PrintedAx (closeAll (sind twoCancelOpen)) := by
  have he : bEmbed (lSharp sourceTwoCancelL) = embedOpen twoCancelOpen := by
    simp only [sourceTwoCancelL,lSharp,lTerm,bEmbed,embedOpen,twoCancelOpen,mulT_eq]
    rfl
  have he' : ordinaryIND (lSharp sourceTwoCancelL) = sind twoCancelOpen := by
    unfold ordinaryIND ordinaryParent sind sindStep pindBase
    rw [he]
  rw [←he']; exact PrintedAx.ordinary sourceTwoCancelL

theorem proof_all_paid_source (hs : Derives [] lessSucc) :
    Derives [] (.all (embedOpen (invOpen proofScan pIdx1 pIdx2))) :=
  proof_all_paid_indices lessZero_source hs

theorem goal_all_paid_source (hs : Derives [] lessSucc) :
    Derives [] (.all (embedOpen (invOpen goalScan gIdx1 gIdx2))) :=
  goal_all_paid_indices lessZero_source hs

#print axioms printed_twoCancel_ordinary
#print axioms proof_all_paid_source
#print axioms goal_all_paid_source
#print axioms less0_congr
#print axioms less_step_prior_congr
#print axioms less0_step_zero
#print axioms less0_zero
#print axioms less0_even
#print axioms less0_odd
#print axioms less0_half_step
#print axioms less0_pind_base
#print axioms less0_pind_step
#print axioms less0_scan_source
#print axioms lessZero_source
#print axioms paid_msp_zero_at_source
#print axioms paid_bit_zero_source
#print axioms less_guard_source
#print axioms less_even_source
#print axioms less_odd_source
#print axioms choose_zero_obj
#print axioms less_step_zero_at
#print axioms twoCancelOpen_source
#print axioms add_two_obj
#print axioms double_succ_obj
#print axioms two_cancel_succ
#print axioms two_cancel_base
#print axioms two_cancel_step
#print axioms two_cancel_closed
#print axioms two_cancel_source
#print axioms actual_paid_msp_zero_source
end
end D2082
