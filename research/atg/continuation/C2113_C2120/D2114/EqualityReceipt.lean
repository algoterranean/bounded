namespace D2114
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106
noncomputable section
set_option maxHeartbeats 4000000

def eqState {n : Nat} (a b r : Term n) : Form n := .and (.eq a b) (.eq r C1)

theorem eqState_transport {n : Nat} {Γ : List (Form n)} (a b r a' b' r' : Term n)
    (ha : Derives Γ (.eq a a')) (hb : Derives Γ (.eq b b')) (hr : Derives Γ (.eq r r'))
    (h : Derives Γ (eqState a b r)) : Derives Γ (eqState a' b' r') :=
  Derives.andI (eq_trans_obj (eq_symm_object ha) (eq_trans_obj (Derives.andL h) hb))
    (eq_trans_obj (eq_symm_object hr) (Derives.andR h))

theorem eqStep_formula {n : Nat} (r p a b : Term n) :
    Derives [] (.eq (quaternary eqStep r p a b)
      (mulT r (eqBitT (bitT a (lenT p)) (bitT b (lenT p))))) := by
  let t := mulT (.var 0 : Term 4) (eqBitT (bitT (.var 2) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1))))
  let s : Sub 4 n := Fin.cases r (Fin.cases p (Fin.cases a (fun _=>b)))
  have h0 : s 0=r := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=b := rfl
  have ht : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub s ht
  unfold eqStep quaternary
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,t,eqBitT,bitT,negT,xorT,
    addT,mulT,succT,mspT,lenT,subst_binary,subst_unary,substTerm,h0,h1,h2,h3,s] using hs

def eqNext {n : Nat} (u v : Bool) (r : Term n) : Term n := if u==v then r else C0
theorem eqNext_congr {n : Nat} {Γ : List (Form n)} (u v : Bool) (r r' : Term n)
    (h : Derives Γ (.eq r r')) : Derives Γ (.eq (eqNext u v r) (eqNext u v r')) := by
  cases u <;> cases v
  · exact h
  · exact Derives.eqRefl _
  · exact Derives.eqRefl _
  · exact h

theorem eqStep_digit_result {n : Nat} {Γ : List (Form n)} (u v : Bool) (r p a b : Term n)
    (ha : Derives Γ (.eq (bitT a (lenT p)) (cv u)))
    (hb : Derives Γ (.eq (bitT b (lenT p)) (cv v)))
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.eq (quaternary eqStep r p a b) (eqNext u v r)) := by
  let bitA := bitT a (lenT p); let bitB := bitT b (lenT p)
  have he := eq_trans_obj (eqBit_congr_source bitA bitB _ _ ha hb) (weak0 (eqBit_ground_source u v))
  have helper (z : Bool) {Δ : List (Form n)}
    (h1 : Derives Δ (.eq (eqBitT bitA bitB) (cv (u==v))))
    (h3 : Derives Δ (.eq r (cv z))) :
      Derives Δ (.eq (quaternary eqStep r p a b) (eqNext u v r)) := by
    have hc := eq_trans_obj (binary_congr_left .mul r (cv z) (eqBitT bitA bitB) h3)
      (binary_congr_right .mul (cv z) (eqBitT bitA bitB) (cv (u==v)) h1)
    have hg : Derives Δ (.eq (mulT (cv z) (cv (u==v))) (cv (z && (u==v)))) := weak0 (ground_mul_bits z (u==v))
    have hn : cv (z && (u==v)) = (eqNext u v (cv z) : Term n) := by cases u <;> cases v <;> cases z <;> rfl
    rw [hn] at hg
    exact eq_trans_obj (weak0 (eqStep_formula r p a b)) (eq_trans_obj hc (eq_trans_obj hg (eqNext_congr u v _ _ (eq_symm_object h3))))
  apply Derives.orE hr
  · exact helper false (wcons _ he) (Derives.hyp (by simp [cv]))
  · exact helper true (wcons _ he) (Derives.hyp (by simp [cv]))

theorem eq_digit_state_fwd {n : Nat} {Γ : List (Form n)} (u v : Bool) (a b r : Term n)
    (h : Derives Γ (eqState (digitT u a) (digitT v b) r)) :
    Derives Γ (eqState a b (eqNext u v r)) := by
  cases u <;> cases v
  · exact Derives.andI (digit_eq_tails false false a b (Derives.andL h)) (Derives.andR h)
  · exact Derives.falseE (even_odd_contradiction a b (Derives.andL h))
  · exact Derives.falseE (even_odd_contradiction b a (eq_symm_object (Derives.andL h)))
  · exact Derives.andI (digit_eq_tails true true a b (Derives.andL h)) (Derives.andR h)

theorem eq_digit_state_back {n : Nat} {Γ : List (Form n)} (u v : Bool) (a b r : Term n)
    (h : Derives Γ (eqState a b (eqNext u v r))) :
    Derives Γ (eqState (digitT u a) (digitT v b) r) := by
  cases u <;> cases v
  · exact Derives.andI (digit_same_eq false a b (Derives.andL h)) (Derives.andR h)
  · exact Derives.falseE (zero_one_false (Derives.andR h))
  · exact Derives.falseE (zero_one_false (Derives.andR h))
  · exact Derives.andI (digit_same_eq true a b (Derives.andL h)) (Derives.andR h)

def beforeEq {n : Nat} (p a b r : Term n) : Form n :=
  eqState (mspT a (lenT p)) (mspT b (lenT p)) r
def afterEq {n : Nat} (p a b r : Term n) : Form n :=
  eqState (mspT a (succT (lenT p))) (mspT b (succT (lenT p))) (quaternary eqStep r p a b)

theorem eqStep_branch {n : Nat} {Γ : List (Form n)} (u v : Bool) (p a b r : Term n)
    (ha : Derives Γ (.eq (mspT a (lenT p)) (digitT u (mspT a (succT (lenT p))))))
    (hb : Derives Γ (.eq (mspT b (lenT p)) (digitT v (mspT b (succT (lenT p))))))
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.and (.imp (beforeEq p a b r) (afterEq p a b r))
      (.imp (afterEq p a b r) (beforeEq p a b r))) := by
  let a' := mspT a (succT (lenT p)); let b' := mspT b (succT (lenT p))
  have hbitA := bit_digit_source u a (lenT p) a' ha
  have hbitB := bit_digit_source v b (lenT p) b' hb
  have hh := eqStep_digit_result u v r p a b hbitA hbitB hr
  apply Derives.andI
  · apply Derives.impI
    have h : Derives (beforeEq p a b r::Γ) (beforeEq p a b r) := Derives.hyp (by simp)
    have h1 := eqState_transport _ _ r _ _ r (wcons _ ha) (wcons _ hb) (Derives.eqRefl _) h
    have h2 := eq_digit_state_fwd u v a' b' r h1
    exact eqState_transport _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) (eq_symm_object (wcons _ hh)) h2
  · apply Derives.impI
    have h : Derives (afterEq p a b r::Γ) (afterEq p a b r) := Derives.hyp (by simp)
    have h1 := eqState_transport _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) (wcons _ hh) h
    have h2 := eq_digit_state_back u v a' b' r h1
    exact eqState_transport _ _ r _ _ r (eq_symm_object (wcons _ ha)) (eq_symm_object (wcons _ hb)) (Derives.eqRefl _) h2

theorem eqStep_source {n : Nat} {Γ : List (Form n)} (p a b r : Term n)
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.and (.imp (beforeEq p a b r) (afterEq p a b r))
      (.imp (afterEq p a b r) (beforeEq p a b r))) := by
  let i := lenT p
  let a' := mspT a (succT i); let b' := mspT b (succT i)
  have hpa : Derives Γ (.or (.eq (mspT a i) (digitT false a')) (.eq (mspT a i) (digitT true a'))) := weak0 (msp_parity_obj a i)
  have hpb : Derives Γ (.or (.eq (mspT b i) (digitT false b')) (.eq (mspT b i) (digitT true b'))) := weak0 (msp_parity_obj b i)
  apply Derives.orE hpa
  · apply Derives.orE (wcons _ hpb)
    · exact eqStep_branch false false p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
    · exact eqStep_branch false true p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
  · apply Derives.orE (wcons _ hpb)
    · exact eqStep_branch true false p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
    · exact eqStep_branch true true p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))


def eqScan3 {n : Nat} (p a b : Term n) : Term n := ternary eqScan p a b
def eqScanState {n : Nat} (p a b : Term n) : Form n := beforeEq p a b (eqScan3 p a b)

-- Exact parameterized recurrence with both original comparison arguments retained.
theorem eq_args_Y3 {n : Nat} (p a b : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appY eqScan t) =
      eqScan3 (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t) a b := by
  unfold appY eqScan3 ternary
  change Term.app eqScan _ = Term.app eqScan _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem eq_args_step3 {n : Nat} (p a b : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appStep eqStep t u) =
      quaternary eqStep (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) u) a b := by
  unfold appStep quaternary
  change Term.app eqStep _ = Term.app eqStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem eqScan_zero3 {n : Nat} (a b : Term n) : Derives [] (.eq (eqScan3 C0 a b) C1) := by
  have h : Derives [] (.eq (appY eqScan z) C1) := scan_zero_rec eqStep
  have hs := Derives.sub (Fin.cases (C0:Term n) (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,subst,eq_args_Y3,subst_zero_hist,subst_const_zero,subst_const_one] using hs

theorem eqScan_even3 {n : Nat} (p a b : Term n) : Derives []
    (.imp (.not (.eq p C0)) (.eq (eqScan3 (mul two p) a b) (quaternary eqStep (eqScan3 p a b) p a b))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s (exact_even_rec eqStep eq_step_boolean)
  have he : scanC eqStep=eqScan := rfl
  rw [he] at hs
  simpa only [List.map_nil,subst,eq_args_Y3,eq_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem eqScan_odd3 {n : Nat} (p a b : Term n) : Derives []
    (.eq (eqScan3 (succ (mul two p)) a b) (quaternary eqStep (eqScan3 p a b) p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hsuc (u : Term 3) : substTerm s (succ u) = succ (substTerm s u) := rfl
  have hs := Derives.sub s (exact_odd_rec eqStep eq_step_boolean)
  have he : scanC eqStep=eqScan := rfl
  rw [he] at hs
  simpa only [List.map_nil,subst,eq_args_Y3,eq_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

theorem eqScan_bool3 {n : Nat} (p a b : Term n) : Derives [] (boolForm (eqScan3 p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s eq_scan_value_boolean
  simpa only [List.map_nil,boolForm,subst,eq_args_Y3,subst_const_zero,subst_const_one,substTerm,h0,s] using hs

theorem eqScan_congr3 {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (eqScan3 p a b) (eqScan3 q a b)) := by
  let P : Form (n+1) := .eq (weaken (eqScan3 p a b)) (eqScan3 (.var 0) (weaken a) (weaken b))
  have hp (t : Term n) : instanceOf P t = .eq (eqScan3 p a b) (eqScan3 t a b) := by
    unfold P instanceOf subst eqScan3
    rw [subst_weaken_term,subst_ternary,subst_weaken_term,subst_weaken_term]; rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

-- Exact half-recursion when the actual paid clock is nonzero.
theorem eqScan_half3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (eqScan3 q a b) (quaternary eqStep (eqScan3 (ms q one) a b) (ms q one) a b)) := by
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
    exact eq_trans_obj (eqScan_congr3 _ _ _ _ he) (Derives.impE (weak0 (eqScan_even3 p a b)) hne)
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    exact eq_trans_obj (eqScan_congr3 _ _ _ _ he) (weak0 (eqScan_odd3 p a b))

-- Transport a scan lex state between equal clocks.
theorem eqScanState_congr {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) (h : Derives Γ (eqScanState p a b)) :
    Derives Γ (eqScanState q a b) := by
  have hl := unary_congr_obj .len _ _ he
  exact eqState_transport _ _ _ _ _ _
    (binary_congr_right .msp a _ _ hl) (binary_congr_right .msp b _ _ hl)
    (eqScan_congr3 p q a b he) h

-- Complete invariant step on the actual nonzero paid clock.
theorem eqScan_step3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.and (.imp (eqScanState (ms q one) a b) (eqScanState q a b))
      (.imp (eqScanState q a b) (eqScanState (ms q one) a b))) := by
  let p := ms q one
  let r := eqScan3 p a b
  have hl : Derives Γ (.eq (lenT q) (succT (lenT p))) := by
    simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
  have hs := eqScan_half3 q a b hn
  have ht := eqStep_source p a b r (weak0 (eqScan_bool3 p a b) : Derives Γ (boolForm r))
  have ha := binary_congr_right .msp a _ _ hl
  have hb := binary_congr_right .msp b _ _ hl
  apply Derives.andI
  · apply Derives.impI
    have h : Derives (eqScanState p a b::Γ) (eqScanState p a b) := Derives.hyp (by simp)
    have h1 := Derives.impE (Derives.andL (wcons _ ht)) h
    exact eqState_transport _ _ _ _ _ _ (eq_symm_object (wcons _ ha)) (eq_symm_object (wcons _ hb)) (eq_symm_object (wcons _ hs)) h1
  · apply Derives.impI
    have h : Derives (eqScanState q a b::Γ) (eqScanState q a b) := Derives.hyp (by simp)
    have h1 := eqState_transport _ _ _ _ _ _ (wcons _ ha) (wcons _ hb) (wcons _ hs) h
    exact Derives.impE (Derives.andR (wcons _ ht)) h1


def eqInv {n : Nat} (p a b : Term n) : Form n :=
  .and (.imp (.eq a b) (eqScanState p a b)) (.imp (eqScanState p a b) (.eq a b))

theorem eq_base_fwd {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.eq a b)) : Derives Γ (eqScanState C0 a b) := by
  have ha := eq_trans_obj (binary_congr_right .msp a (lenT C0) C0 len_zero_obj) (msp_zero_obj a)
  have hb := eq_trans_obj (binary_congr_right .msp b (lenT C0) C0 len_zero_obj) (msp_zero_obj b)
  have hs := eqScan_zero3 a b
  have ht : Derives Γ (eqState a b C1) := Derives.andI h (Derives.eqRefl _)
  exact eqState_transport _ _ _ _ _ _ (eq_symm_object (weak0 ha)) (eq_symm_object (weak0 hb))
    (eq_symm_object (weak0 hs)) ht

theorem eq_base_back {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (eqScanState C0 a b)) : Derives Γ (.eq a b) := by
  have ha := eq_trans_obj (binary_congr_right .msp a (lenT C0) C0 len_zero_obj) (msp_zero_obj a)
  have hb := eq_trans_obj (binary_congr_right .msp b (lenT C0) C0 len_zero_obj) (msp_zero_obj b)
  have hs := eqScan_zero3 a b
  have ht : Derives Γ (eqState a b C1) := eqState_transport _ _ _ _ _ _ (weak0 ha) (weak0 hb) (weak0 hs) h
  exact Derives.andL ht

theorem eq_inv_base {n : Nat} (a b : Term n) : Derives [] (eqInv C0 a b) := by
  apply Derives.andI <;> apply Derives.impI
  · exact eq_base_fwd a b (Derives.hyp (by simp))
  · exact eq_base_back a b (Derives.hyp (by simp))

theorem eq_inv_half {n : Nat} (p a b : Term n) : Derives [] (.imp (eqInv (ms p one) a b) (eqInv p a b)) := by
  apply Derives.impI
  let q := ms p one
  have hi : Derives [eqInv q a b] (eqInv q a b) := Derives.hyp (by simp)
  apply Derives.orE (weak0 (em_obj (.eq p C0)))
  · let Γ : List (Form n) := [.eq p C0, eqInv q a b]
    have he : Derives Γ (.eq p C0) := Derives.hyp (by simp [Γ])
    apply Derives.andI <;> apply Derives.impI
    · exact eqScanState_congr C0 p a b (eq_symm_object (wcons _ he)) (eq_base_fwd a b (Derives.hyp (by simp)))
    · exact eq_base_back a b (eqScanState_congr p C0 a b (wcons _ he) (Derives.hyp (by simp)))
  · let Γ : List (Form n) := [.not (.eq p C0),eqInv q a b]
    have hn : Derives Γ (.not (.eq p C0)) := Derives.hyp (by simp [Γ])
    have hs := eqScan_step3 p a b hn
    have hh : Derives Γ (eqInv q a b) := wcons _ hi
    apply Derives.andI <;> apply Derives.impI
    · have ht : Derives (.eq a b::Γ) (.eq a b) := Derives.hyp (by simp)
      have h1 := Derives.impE (Derives.andL (wcons _ hh)) ht
      exact Derives.impE (Derives.andL (wcons _ hs)) h1
    · have ht : Derives (eqScanState p a b::Γ) (eqScanState p a b) := Derives.hyp (by simp)
      have h1 := Derives.impE (Derives.andR (wcons _ hs)) ht
      exact Derives.impE (Derives.andR (wcons _ hh)) h1

def eqStateOpen {n : Nat} (a b r : Term n) : OpenFormula n := .and (.eq a b) (.eq r C1)
def eqScanStateOpen {n : Nat} (p a b : Term n) : OpenFormula n :=
  eqStateOpen (mspT a (lenT p)) (mspT b (lenT p)) (eqScan3 p a b)
def eqInvOpen : OpenFormula 3 :=
  .and (.imp (.eq (.var 1) (.var 2)) (eqScanStateOpen (.var 0) (.var 1) (.var 2)))
       (.imp (eqScanStateOpen (.var 0) (.var 1) (.var 2)) (.eq (.var 1) (.var 2)))

theorem eqInv_base : Derives [] (pindBase eqInvOpen) := by
  have hh := eq_inv_base (.var 0 : Term 2) (.var 1)
  simpa only [pindBase,eqInvOpen,eqScanStateOpen,eqStateOpen,embedOpen,instanceOf,subst,eqScan3,
    subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,plug,eqInv,eqScanState,beforeEq,eqState,mspT] using hh

theorem eqInv_step : Derives [] (.all (.imp (pindParent eqInvOpen) (embedOpen eqInvOpen))) := by
  apply Derives.allI
  have he : pindParent eqInvOpen = eqInv (ms (.var 0) one) (.var 1 : Term 3) (.var 2) := by
    unfold pindParent eqInvOpen eqScanStateOpen eqStateOpen eqInv eqScanState beforeEq eqState eqScan3
    simp only [embedOpen,subst,subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,mspT]; rfl
  rw [he]
  exact eq_inv_half (.var 0 : Term 3) (.var 1) (.var 2)

theorem all_paid_eq : Derives [] (.all (embedOpen eqInvOpen)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction eqInvOpen)) eqInv_base) eqInv_step

theorem paid_eq_at {n : Nat} (p a b : Term n) : Derives [] (eqInv p a b) := by
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have hs := Derives.sub s all_paid_eq
  have he := Derives.allE p hs
  have hform : instanceOf (subst (liftSub s) (embedOpen eqInvOpen)) p = eqInv p a b := by
    unfold eqInvOpen eqScanStateOpen eqStateOpen eqInv eqScanState beforeEq eqState eqScan3 instanceOf
    simp only [embedOpen,subst,subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,mspT]
    have h0 : liftSub s 0 = (.var 0 : Term (n+1)) := rfl
    have h1 : liftSub s 1 = weaken a := rfl
    have h2 : liftSub s 2 = weaken b := rfl
    simp only [h0,h1,h2,subst_weaken_term,substTerm,plug]; rfl
  simpa only [List.map_nil,hform] using he

theorem eqCode_expand {n : Nat} (a b : Term n) :
    Derives [] (.eq (ATG.G2036.eqT a b) (eqScan3 (lessClock a b) a b)) := by
  let t : Term 2 := ternary eqScan (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1)
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have ht : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub s ht
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using hs
  have hterm : substTerm s t = eqScan3 (lessClock a b) a b := by
    unfold t eqScan3 lessClock
    simp only [subst_ternary,subst_succT,addT,subst_binary,substTerm,h0,h1]
  rw [hterm] at hform; exact hform

def eqCorrectF {n : Nat} (a b : Term n) : Form n :=
  .and (.imp (.eq (ATG.G2036.eqT a b) C1) (.eq a b))
       (.imp (.eq a b) (.eq (ATG.G2036.eqT a b) C1))

theorem eqCorrect_source {n : Nat} (a b : Term n) : Derives [] (eqCorrectF a b) := by
  let q := lessClock a b
  let r := eqScan3 q a b
  have hx := lessClock_satA a b
  have hy := lessClock_satB a b
  have he := eqCode_expand a b
  have hi := paid_eq_at q a b
  apply Derives.andI
  · apply Derives.impI
    have h : Derives [.eq (ATG.G2036.eqT a b) C1] (.eq (ATG.G2036.eqT a b) C1) := Derives.hyp (by simp)
    have hr : Derives [.eq (ATG.G2036.eqT a b) C1] (.eq r C1) := eq_trans_obj (eq_symm_object (weak0 he)) h
    have hl : Derives [.eq (ATG.G2036.eqT a b) C1] (eqState C0 C0 r) := Derives.andI (Derives.eqRefl _) hr
    have ht := eqState_transport _ _ _ _ _ _ (eq_symm_object (weak0 hx)) (eq_symm_object (weak0 hy)) (Derives.eqRefl _) hl
    exact Derives.impE (Derives.andR (weak0 hi)) ht
  · apply Derives.impI
    have h : Derives [.eq a b] (.eq a b) := Derives.hyp (by simp)
    have ht := Derives.impE (Derives.andL (weak0 hi)) h
    have hl : Derives [.eq a b] (eqState C0 C0 r) := eqState_transport _ _ _ _ _ _ (weak0 hx) (weak0 hy) (Derives.eqRefl _) ht
    exact eq_trans_obj (weak0 he) (Derives.andR hl)

theorem archived_eqCorrect (a b : Term 2) : Archived.PrintedProvable (Archived.closeAll (eqCorrectF a b)) :=
  exact_archived_transfer _ (eqCorrect_source a b)

-- Goal checker now provides actual primitive equality, not merely eqCode bit.
def goalLocalEquality : Form 6 :=
  let i := lenT (qvar : Term 6)
  let j := mulT C2 i
  let idx := sliceT (.var 2) (.var 5) j
  let want := sliceT (.var 2) (.var 5) (succT j)
  .and (strictF idx (lenT (.var 4))) (.eq want (rowField (.var 2) (.var 3) idx C0))

theorem goal_receipt_equality_source :
    Derives [] (.imp (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) goalLocalEquality) := by
  apply Derives.impI
  let Γ : List (Form 6) := [.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))]
  have h : Derives Γ (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) := Derives.hyp (by simp [Γ])
  have ht : Derives Γ goalLocalPrimitive := Derives.impE (weak0 goal_receipt_primitive_source) h
  let i := lenT (qvar : Term 6)
  let j := mulT C2 i
  let idx := sliceT (.var 2) (.var 5) j
  let want := sliceT (.var 2) (.var 5) (succT j)
  let row := rowField (.var 2) (.var 3) idx C0
  have he : Derives Γ (.eq (ATG.G2036.eqT want row) C1) := Derives.andR ht
  exact Derives.andI (Derives.andL ht) (Derives.impE (Derives.andL (weak0 (eqCorrect_source want row))) he)

theorem archived_goal_receipt_equality :
    Archived.PrintedProvable (Archived.closeAll (.imp (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) goalLocalEquality)) :=
  exact_archived_transfer _ goal_receipt_equality_source

-- Actual original weak/res flag Boolean membership, not semantic eval.
theorem weak_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app weakStep (vars 4)))) := by
  apply Derives.impI
  let t := mulT (.var 0 : Term 4) (orT (negT (bitT (.var 2) (lenT (.var 1)))) (bitT (.var 3) (lenT (.var 1))))
  have hc : Derives [boolForm (.var 0)] (.eq (.app weakStep (vars 4)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) := bool_mul_obj _ _ (Derives.hyp (by simp)) (weak0 (bit_boolean _))
  exact bool_replace _ _ (eq_symm_object hc) hb

theorem weak_scan_bool : Derives [] (boolForm (appY weakScan (.var 0))) :=
  scan_all_elim weakStep (paid_scan_boolean weakStep weak_step_boolean)

theorem weak_boolean_at {n : Nat} (a b : Term n) : Derives [] (boolForm (binary weakCode a b)) := by
  let t : Term 2 := ternary weakScan (.var 0) (.var 0) (.var 1)
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  let s3 : Sub 3 n := Fin.cases a (Fin.cases a (fun _=>b))
  have hs := Derives.sub s3 weak_scan_bool
  have he : substTerm s3 (appY weakScan (.var 0)) = ternary weakScan a a b := by
    unfold appY ternary
    change Term.app weakScan _ = Term.app weakScan _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ k=>cases k using Fin.cases <;> rfl
  have hb : Derives [] (boolForm (ternary weakScan a a b)) := by simpa only [List.map_nil,subst_bool,he] using hs
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hc : Derives [] (.eq (binary weakCode a b) (ternary weakScan a a b)) := by
    unfold weakCode binary
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,t,subst_ternary,substTerm,s] using ht
  exact bool_replace _ _ (eq_symm_object hc) hb

theorem res_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app resStep (vars 6)))) := by
  apply Derives.impI
  let t := mulT (.var 0 : Term 6)
    (eqBitT (bitT (.var 4) (lenT (.var 1)))
      (orT (mulT (bitT (.var 2) (lenT (.var 1))) (negT (ATG.G2036.eqT (lenT (.var 1)) (.var 5))))
       (mulT (bitT (.var 3) (lenT (.var 1))) (negT (ATG.G2036.eqT (lenT (.var 1)) (flipT (.var 5)))))))
  have hc : Derives [boolForm (.var 0)] (.eq (.app resStep (vars 6)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) := bool_mul_obj _ _ (Derives.hyp (by simp)) (weak0 (bit_boolean _))
  exact bool_replace _ _ (eq_symm_object hc) hb

theorem res_scan_bool : Derives [] (boolForm (appY resScan (.var 0))) :=
  scan_all_elim resStep (paid_scan_boolean resStep res_step_boolean)

theorem res_boolean_at {n : Nat} (a b r p : Term n) :
    Derives [] (boolForm (quaternary resCode a b r p)) := by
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
  let s5 : Sub 5 n := Fin.cases clock (Fin.cases a (Fin.cases b (Fin.cases r (fun _=>p))))
  have hs := Derives.sub s5 res_scan_bool
  have hscan : substTerm s5 (appY resScan (.var 0)) = resScanT clock a b r p := by
    unfold appY resScanT
    change Term.app resScan _ = Term.app resScan _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ k=>cases k using Fin.cases with
      | zero=>rfl
      | succ l=>cases l using Fin.cases with
        | zero=>rfl
        | succ m=>cases m using Fin.cases <;> rfl
  have hB : Derives [] (boolForm (resScanT clock a b r p)) := by
    simpa only [List.map_nil,subst_bool,hscan] using hs
  have hh : Derives [] (boolForm body) := bool_mul_obj _ _
    (bool_mul_obj _ _ (bit_boolean _) (bit_boolean _)) hB
  exact bool_replace _ _ (eq_symm_object he) hh

theorem or_congr_source {n : Nat} {Γ : List (Form n)} (a b a' b' : Term n)
    (ha : Derives Γ (.eq a a')) (hb : Derives Γ (.eq b b')) :
    Derives Γ (.eq (orT a b) (orT a' b')) := by
  have hx := unary_congr_obj bit0Code _ _
    (eq_trans_obj (binary_congr_left .add a a' b ha) (binary_congr_right .add a' b b' hb))
  have hm := eq_trans_obj (binary_congr_left .mul a a' b ha) (binary_congr_right .mul a' b b' hb)
  exact unary_congr_obj bit0Code _ _ (eq_trans_obj (binary_congr_left .add _ _ _ hx) (binary_congr_right .add _ _ _ hm))

theorem or_ground_source {n : Nat} (u v : Bool) :
    Derives [] (.eq (orT (cv u : Term n) (cv v)) (cv (u || v))) := by
  have hx := xor_ground_source (n:=n) u v
  have hm := ground_mul_bits (n:=n) u v
  have hc := unary_congr_obj bit0Code _ _ (eq_trans_obj (binary_congr_left .add _ _ _ hx) (binary_congr_right .add _ _ _ hm))
  have ht := xor_ground_source (n:=n) (xor u v) (u && v)
  have hbit : xor (xor u v) (u && v) = (u || v) := by cases u <;> cases v <;> rfl
  rw [hbit] at ht
  exact eq_trans_obj hc ht

theorem bool_or_one {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (boolForm a)) (hb : Derives Γ (boolForm b))
    (h : Derives Γ (.eq (orT a b) C1)) : Derives Γ (.or (.eq a C1) (.eq b C1)) := by
  apply Derives.orE ha
  · apply Derives.orE (wcons _ hb)
    · have h0 : Derives (.eq b C0::.eq a C0::Γ) (.eq a C0) := Derives.hyp (by simp)
      have h1 : Derives (.eq b C0::.eq a C0::Γ) (.eq b C0) := Derives.hyp (by simp)
      have he := eq_trans_obj (or_congr_source a b C0 C0 h0 h1) (weak0 (or_ground_source false false))
      exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object he) (wcons _ (wcons _ h))))
    · exact Derives.orR (Derives.hyp (by simp))
  · exact Derives.orL (Derives.hyp (by simp))

theorem mul_one_intro {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (.eq a C1)) (hb : Derives Γ (.eq b C1)) : Derives Γ (.eq (mulT a b) C1) :=
  eq_trans_obj (eq_trans_obj (binary_congr_left .mul a C1 b ha) (binary_congr_right .mul C1 b C1 hb))
    (weak0 (ground_mul_bits true true))

-- Exact original zero test.
theorem zero_ground_source {n : Nat} : Derives [] (.eq (zeroT (C0:Term n)) C1) := by
  have h : Derives [] (.eq (unary zcheckCode (C0:Term 1)) C1) := by rw [←appY_unary]; exact zero_zero_obj
  have hs := Derives.sub (fun _=>(C0:Term n)) h
  simpa only [List.map_nil,subst,subst_unary,subst_const_zero,subst_const_one] using hs

theorem zero_even_at {n : Nat} (a : Term n) : Derives [] (.imp (.not (.eq a C0)) (.eq (zeroT (mulT C2 a)) C0)) := by
  have h : Derives [] (.imp (.not (.eq (.var 0) (C0:Term 1))) (.eq (unary zcheckCode (mulT C2 (.var 0))) C0)) := by
    rw [mulT_eq,←appY_unary]; exact zero_even_obj
  have hs := Derives.sub (fun _=>a) h
  simpa only [List.map_nil,subst,subst_unary,subst_const_zero,mulT,subst_binary,subst_c2,substTerm] using hs

theorem zero_odd_at {n : Nat} (a : Term n) : Derives [] (.eq (zeroT (succT (mulT C2 a))) C0) := by
  have h : Derives [] (.eq (unary zcheckCode (succT (mulT C2 (.var 0)))) (C0:Term 1)) := by
    rw [mulT_eq,←appY_unary]; exact zero_odd_obj
  have hs := Derives.sub (fun _=>a) h
  simpa only [List.map_nil,subst,subst_unary,subst_const_zero,subst_succT,mulT,subst_binary,subst_c2,substTerm] using hs

def zeroCorrectF {n : Nat} (a : Term n) : Form n :=
  .and (.imp (.eq (zeroT a) C1) (.eq a C0)) (.imp (.eq a C0) (.eq (zeroT a) C1))

theorem zeroCorrect_source {n : Nat} (a : Term n) : Derives [] (zeroCorrectF a) := by
  apply Derives.andI
  · apply Derives.impI
    let p := mspT a C1
    let Γ : List (Form n) := [.eq (zeroT a) C1]
    have h : Derives Γ (.eq (zeroT a) C1) := Derives.hyp (by simp [Γ])
    have hp : Derives Γ (.or (.eq a (mulT C2 p)) (.eq a (succT (mulT C2 p)))) := weak0 (parity_obj a)
    apply Derives.orE hp
    · let Δ := (.eq a (mulT C2 p))::Γ
      have he : Derives Δ (.eq a (mulT C2 p)) := Derives.hyp (by simp [Δ])
      apply Derives.orE (weak0 (em_obj (.eq p C0)))
      · have hz : Derives (.eq p C0::Δ) (.eq p C0) := Derives.hyp (by simp)
        exact eq_trans_obj (wcons _ he) (eq_trans_obj (binary_congr_right .mul C2 p C0 hz) (weak0 (mul_zero_obj C2)))
      · have hn : Derives (.not (.eq p C0)::Δ) (.not (.eq p C0)) := Derives.hyp (by simp)
        have hh := eq_trans_obj (unary_congr_obj zcheckCode _ _ (wcons _ he)) (Derives.impE (weak0 (zero_even_at p)) hn)
        exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hh) (wcons _ (wcons _ h))))
    · let Δ := (.eq a (succT (mulT C2 p)))::Γ
      have he : Derives Δ (.eq a (succT (mulT C2 p))) := Derives.hyp (by simp [Δ])
      have hh := eq_trans_obj (unary_congr_obj zcheckCode _ _ he) (weak0 (zero_odd_at p))
      exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hh) (wcons _ h)))
  · apply Derives.impI
    have he : Derives [.eq a C0] (.eq a C0) := Derives.hyp (by simp)
    exact eq_trans_obj (unary_congr_obj zcheckCode _ _ he) (weak0 zero_ground_source)

-- Explicit original row fields in the preserved 7-variable physical context.
def rowI : Term 7 := lenT qvar
def rowW : Term 7 := .var 2
def rowBase : Term 7 := .var 3
def rowBC : Term 7 := .var 4
def rowPack : Term 7 := .var 5
def rowCap : Term 7 := .var 6
def rowResult : Term 7 := rowField rowW rowPack rowI C0
def rowTag : Term 7 := rowField rowW rowPack rowI C1
def rowX : Term 7 := rowField rowW rowPack rowI C2
def rowY : Term 7 := rowField rowW rowPack rowI C3
def rowPivot : Term 7 := rowField rowW rowPack rowI C4
def rowU : Term 7 := rowField rowW rowPack rowX C0
def rowV : Term 7 := rowField rowW rowPack rowY C0
def rowPremise : Term 7 := sliceT rowW rowBase rowX
def inputFlag : Term 7 := mulT (ATG.G2036.eqT rowTag C0) (mulT (lessT rowX (lenT rowBC)) (ATG.G2036.eqT rowResult rowPremise))
def resFlag : Term 7 := mulT (ATG.G2036.eqT rowTag C1) (mulT (mulT (lessT rowX rowI) (lessT rowY rowI))
    (quaternary resCode rowU rowV rowResult rowPivot))
def weakFlag : Term 7 := mulT (ATG.G2036.eqT rowTag C2) (mulT (lessT rowX rowI) (binary weakCode rowU rowResult))
def inputRule : Form 7 := .and (.eq rowTag C0) (.and (strictF rowX (lenT rowBC)) (.eq rowResult rowPremise))
def resRule : Form 7 := .and (.eq rowTag C1) (.and (.and (strictF rowX rowI) (strictF rowY rowI))
    (.eq (quaternary resCode rowU rowV rowResult rowPivot) C1))
def weakRule : Form 7 := .and (.eq rowTag C2) (.and (strictF rowX rowI) (.eq (binary weakCode rowU rowResult) C1))

theorem inputFlag_bool : Derives [] (boolForm inputFlag) := bool_mul_obj _ _ (eq_boolean_at _ _)
  (bool_mul_obj _ _ (less_boolean_at _ _) (eq_boolean_at _ _))
theorem resFlag_bool : Derives [] (boolForm resFlag) := bool_mul_obj _ _ (eq_boolean_at _ _)
  (bool_mul_obj _ _ (bool_mul_obj _ _ (less_boolean_at _ _) (less_boolean_at _ _)) (res_boolean_at _ _ _ _))
theorem weakFlag_bool : Derives [] (boolForm weakFlag) := bool_mul_obj _ _ (eq_boolean_at _ _)
  (bool_mul_obj _ _ (less_boolean_at _ _) (weak_boolean_at _ _))

theorem inputFlag_decode {Γ : List (Form 7)} (h : Derives Γ (.eq inputFlag C1)) : Derives Γ inputRule := by
  have htag : Derives Γ (boolForm (ATG.G2036.eqT rowTag C0)) := weak0 (eq_boolean_at rowTag C0)
  have hlt : Derives Γ (boolForm (lessT rowX (lenT rowBC))) := weak0 (less_boolean_at rowX (lenT rowBC))
  have heq : Derives Γ (boolForm (ATG.G2036.eqT rowResult rowPremise)) := weak0 (eq_boolean_at rowResult rowPremise)
  have hs := bool_product_one _ _ htag (bool_mul_obj _ _ hlt heq) h
  have ht := bool_product_one _ _ hlt heq (Derives.andR hs)
  exact Derives.andI (Derives.impE (Derives.andL (weak0 (eqCorrect_source rowTag C0))) (Derives.andL hs))
    (Derives.andI (Derives.impE (Derives.andL (weak0 (lessCorrect_source rowX (lenT rowBC)))) (Derives.andL ht))
      (Derives.impE (Derives.andL (weak0 (eqCorrect_source rowResult rowPremise))) (Derives.andR ht)))

theorem resFlag_decode {Γ : List (Form 7)} (h : Derives Γ (.eq resFlag C1)) : Derives Γ resRule := by
  have htag : Derives Γ (boolForm (ATG.G2036.eqT rowTag C1)) := weak0 (eq_boolean_at rowTag C1)
  have hlt : Derives Γ (boolForm (lessT rowX rowI)) := weak0 (less_boolean_at rowX rowI)
  have hly : Derives Γ (boolForm (lessT rowY rowI)) := weak0 (less_boolean_at rowY rowI)
  have hres : Derives Γ (boolForm (quaternary resCode rowU rowV rowResult rowPivot)) := weak0 (res_boolean_at _ _ _ _)
  have hpair := bool_mul_obj _ _ hlt hly
  have hs := bool_product_one _ _ htag (bool_mul_obj _ _ hpair hres) h
  have ht := bool_product_one _ _ hpair hres (Derives.andR hs)
  have hv := bool_product_one _ _ hlt hly (Derives.andL ht)
  exact Derives.andI (Derives.impE (Derives.andL (weak0 (eqCorrect_source rowTag C1))) (Derives.andL hs))
    (Derives.andI (Derives.andI (Derives.impE (Derives.andL (weak0 (lessCorrect_source rowX rowI))) (Derives.andL hv))
      (Derives.impE (Derives.andL (weak0 (lessCorrect_source rowY rowI))) (Derives.andR hv))) (Derives.andR ht))

theorem weakFlag_decode {Γ : List (Form 7)} (h : Derives Γ (.eq weakFlag C1)) : Derives Γ weakRule := by
  have htag : Derives Γ (boolForm (ATG.G2036.eqT rowTag C2)) := weak0 (eq_boolean_at rowTag C2)
  have hlt : Derives Γ (boolForm (lessT rowX rowI)) := weak0 (less_boolean_at rowX rowI)
  have hw : Derives Γ (boolForm (binary weakCode rowU rowResult)) := weak0 (weak_boolean_at _ _)
  have hs := bool_product_one _ _ htag (bool_mul_obj _ _ hlt hw) h
  have ht := bool_product_one _ _ hlt hw (Derives.andR hs)
  exact Derives.andI (Derives.impE (Derives.andL (weak0 (eqCorrect_source rowTag C2))) (Derives.andL hs))
    (Derives.andI (Derives.impE (Derives.andL (weak0 (lessCorrect_source rowX rowI))) (Derives.andL ht)) (Derives.andR ht))

def rowRule : Form 7 := .and (.eq (mspT rowResult rowCap) C0) (.or inputRule (.or resRule weakRule))
def rowRuleClaim : Form 7 := .imp (.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar))) rowRule

theorem rowRule_source : Derives [] rowRuleClaim := by
  apply Derives.impI
  let Γ : List (Form 7) := [.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar))]
  have h : Derives Γ (.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar))) := Derives.hyp (by simp [Γ])
  have ht : Derives Γ proofLocalActual := Derives.impE (weak0 proof_receipt_local_source) h
  have hcap : Derives Γ (.eq (zeroT (mspT rowResult rowCap)) C1) := Derives.andL ht
  have hrule : Derives Γ (.eq (orT inputFlag (orT resFlag weakFlag)) C1) := Derives.andR ht
  apply Derives.andI
  · exact Derives.impE (Derives.andL (weak0 (zeroCorrect_source (mspT rowResult rowCap)))) hcap
  · have hv := bool_or_one inputFlag (orT resFlag weakFlag) (weak0 inputFlag_bool) (weak0 (bit_boolean _)) hrule
    apply Derives.orE hv
    · exact Derives.orL (inputFlag_decode (Derives.hyp (by simp)))
    · have h' : Derives (.eq (orT resFlag weakFlag) C1::Γ) (.eq (orT resFlag weakFlag) C1) := Derives.hyp (by simp)
      have h'' := bool_or_one resFlag weakFlag (weak0 resFlag_bool) (weak0 weakFlag_bool) h'
      apply Derives.orE h''
      · exact Derives.orR (Derives.orL (resFlag_decode (Derives.hyp (by simp))))
      · exact Derives.orR (Derives.orR (weakFlag_decode (Derives.hyp (by simp))))

-- Concrete assignment soundness of the original input rule: the exact
-- decoded mask is the premise mask, so the original satCode transports.
def inputSatisfied {n : Nat} (result premise assignment : Term n) : Form n :=
  .imp (.and (.eq result premise) (.eq (binary satCode premise assignment) C1)) (.eq (binary satCode result assignment) C1)

theorem input_assignment_source {n : Nat} (result premise assignment : Term n) :
    Derives [] (inputSatisfied result premise assignment) := by
  apply Derives.impI
  have h : Derives [.and (.eq result premise) (.eq (binary satCode premise assignment) C1)]
      (.and (.eq result premise) (.eq (binary satCode premise assignment) C1)) := Derives.hyp (by simp)
  exact eq_trans_obj (binary_congr_left satCode result premise assignment (Derives.andL h)) (Derives.andR h)

theorem archived_rowRule : Archived.PrintedProvable (Archived.closeAll rowRuleClaim) :=
  exact_archived_transfer _ rowRule_source
theorem archived_input_assignment (result premise assignment : Term 3) :
    Archived.PrintedProvable (Archived.closeAll (inputSatisfied result premise assignment)) :=
  exact_archived_transfer _ (input_assignment_source result premise assignment)

-- Actual local literal-satisfaction flag shared by both clause masks.
def literalMatch {n : Nat} (p assignment : Term n) : Term n :=
  eqBitT (unary bit0Code (lenT p)) (bitT assignment (mspT (lenT p) C1))
def satLiteral {n : Nat} (p a assignment : Term n) : Term n :=
  mulT (bitT a (lenT p)) (literalMatch p assignment)

theorem satStep_formula {n : Nat} (r p a assignment : Term n) :
    Derives [] (.eq (quaternary satStep r p a assignment) (orT r (satLiteral p a assignment))) := by
  let t := orT (.var 0 : Term 4) (satLiteral (.var 1) (.var 2) (.var 3))
  let s : Sub 4 n := Fin.cases r (Fin.cases p (Fin.cases a (fun _=>assignment)))
  have h0 : s 0=r := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=assignment := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = orT r (satLiteral p a assignment) := by
    unfold t satLiteral literalMatch orT eqBitT bitT negT xorT addT mulT succT mspT lenT
    simp only [subst_binary,subst_unary,subst_const_one,substTerm,h0,h1,h2,h3]
  rw [he] at hform
  exact hform

theorem weakStep_formula {n : Nat} (r p a b : Term n) :
    Derives [] (.eq (quaternary weakStep r p a b)
      (mulT r (orT (negT (bitT a (lenT p))) (bitT b (lenT p))))) := by
  let t := mulT (.var 0 : Term 4) (orT (negT (bitT (.var 2) (lenT (.var 1)))) (bitT (.var 3) (lenT (.var 1))))
  let s : Sub 4 n := Fin.cases r (Fin.cases p (Fin.cases a (fun _=>b)))
  have h0 : s 0=r := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=b := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = mulT r (orT (negT (bitT a (lenT p))) (bitT b (lenT p))) := by
    unfold t orT bitT negT xorT addT mulT succT mspT lenT
    simp only [subst_binary,subst_unary,substTerm,h0,h1,h2,h3]
  rw [he] at hform; exact hform

theorem satLiteral_bool {n : Nat} (p a assignment : Term n) :
    Derives [] (boolForm (satLiteral p a assignment)) :=
  bool_mul_obj _ _ (bit_boolean _) (bit_boolean _)

theorem or_accept_left {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (.eq a C1)) (hb : Derives Γ (boolForm b)) : Derives Γ (.eq (orT a b) C1) := by
  apply Derives.orE hb
  · have h : Derives (.eq b C0::Γ) (.eq b C0) := Derives.hyp (by simp)
    exact eq_trans_obj (or_congr_source a b C1 C0 (wcons _ ha) h) (weak0 (or_ground_source true false))
  · have h : Derives (.eq b C1::Γ) (.eq b C1) := Derives.hyp (by simp)
    exact eq_trans_obj (or_congr_source a b C1 C1 (wcons _ ha) h) (weak0 (or_ground_source true true))

theorem or_accept_right {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (boolForm a)) (hb : Derives Γ (.eq b C1)) : Derives Γ (.eq (orT a b) C1) := by
  apply Derives.orE ha
  · have h : Derives (.eq a C0::Γ) (.eq a C0) := Derives.hyp (by simp)
    exact eq_trans_obj (or_congr_source a b C0 C1 h (wcons _ hb)) (weak0 (or_ground_source false true))
  · have h : Derives (.eq a C1::Γ) (.eq a C1) := Derives.hyp (by simp)
    exact eq_trans_obj (or_congr_source a b C1 C1 h (wcons _ hb)) (weak0 (or_ground_source true true))

theorem weakStep_decode {n : Nat} {Γ : List (Form n)} (r p a b : Term n)
    (hr : Derives Γ (boolForm r)) (h : Derives Γ (.eq (quaternary weakStep r p a b) C1)) :
    Derives Γ (.and (.eq r C1) (.imp (.eq (bitT a (lenT p)) C1) (.eq (bitT b (lenT p)) C1))) := by
  let a' := bitT a (lenT p); let b' := bitT b (lenT p)
  have hc := eq_trans_obj (eq_symm_object (weak0 (weakStep_formula r p a b))) h
  have ht := bool_product_one _ _ hr (weak0 (bit_boolean _)) hc
  apply Derives.andI (Derives.andL ht)
  apply Derives.impI
  have ha : Derives (.eq a' C1::Γ) (.eq a' C1) := Derives.hyp (by simp)
  have hor : Derives (.eq a' C1::Γ) (.or (.eq (negT a') C1) (.eq b' C1)) := bool_or_one (negT a') b' (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) (wcons _ (Derives.andR ht))
  apply Derives.orE hor
  · have hneg : Derives (.eq (negT a') C1::.eq a' C1::Γ) (.eq (negT a') C1) := Derives.hyp (by simp)
    have hz : Derives (.eq (negT a') C1::.eq a' C1::Γ) (.eq (negT a') C0) := eq_trans_obj (neg_congr a' C1 (wcons _ ha)) (weak0 (neg_ground true))
    exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hz) hneg))
  · exact Derives.hyp (by simp [a',b'])

theorem satStep_decode {n : Nat} {Γ : List (Form n)} (r p a assignment : Term n)
    (hr : Derives Γ (boolForm r))
    (h : Derives Γ (.eq (quaternary satStep r p a assignment) C1)) :
    Derives Γ (.or (.eq r C1) (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1))) := by
  have hc := eq_trans_obj (eq_symm_object (weak0 (satStep_formula r p a assignment))) h
  have ht := bool_or_one r (satLiteral p a assignment) hr (weak0 (satLiteral_bool _ _ _)) hc
  apply Derives.orE ht
  · exact Derives.orL (Derives.hyp (by simp))
  · have hh : Derives (.eq (satLiteral p a assignment) C1::Γ) (.eq (satLiteral p a assignment) C1) := Derives.hyp (by simp)
    exact Derives.orR (bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) hh)

theorem satStep_prior_accept {n : Nat} {Γ : List (Form n)} (r p a assignment : Term n)
    (hr : Derives Γ (.eq r C1)) : Derives Γ (.eq (quaternary satStep r p a assignment) C1) :=
  eq_trans_obj (weak0 (satStep_formula r p a assignment)) (or_accept_left r _ hr (weak0 (satLiteral_bool _ _ _)))

theorem satStep_literal_accept {n : Nat} {Γ : List (Form n)} (r p a assignment : Term n)
    (hr : Derives Γ (boolForm r)) (ha : Derives Γ (.eq (bitT a (lenT p)) C1))
    (hm : Derives Γ (.eq (literalMatch p assignment) C1)) :
    Derives Γ (.eq (quaternary satStep r p a assignment) C1) :=
  eq_trans_obj (weak0 (satStep_formula r p a assignment)) (or_accept_right r _ hr (mul_one_intro _ _ ha hm))

-- Exact local weakening assignment transition: shared paid prefix and the
-- same assignment. The previous paid-prefix soundness is the induction
-- hypothesis; current bits are decoded from the actual weakStep checker.
def weakeningLocalF {n : Nat} (rw ra rb p a b assignment : Term n) : Form n :=
  .imp (boolForm rw) (.imp (boolForm ra) (.imp (boolForm rb)
  (.imp (.imp (.and (.eq rw C1) (.eq ra C1)) (.eq rb C1))
  (.imp (.and (.eq (quaternary weakStep rw p a b) C1) (.eq (quaternary satStep ra p a assignment) C1))
    (.eq (quaternary satStep rb p b assignment) C1)))))

theorem weakening_local_source {n : Nat} (rw ra rb p a b assignment : Term n) :
    Derives [] (weakeningLocalF rw ra rb p a b assignment) := by
  apply Derives.impI; apply Derives.impI; apply Derives.impI; apply Derives.impI; apply Derives.impI
  let ih : Form n := .imp (.and (.eq rw C1) (.eq ra C1)) (.eq rb C1)
  let head : Form n := .and (.eq (quaternary weakStep rw p a b) C1) (.eq (quaternary satStep ra p a assignment) C1)
  let Γ : List (Form n) := [head,ih,boolForm rb,boolForm ra,boolForm rw]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hRw : Derives Γ (boolForm rw) := Derives.hyp (by simp [Γ])
  have hRa : Derives Γ (boolForm ra) := Derives.hyp (by simp [Γ])
  have hRb : Derives Γ (boolForm rb) := Derives.hyp (by simp [Γ])
  have hI : Derives Γ ih := Derives.hyp (by simp [Γ])
  have hw := weakStep_decode rw p a b hRw (Derives.andL h)
  have hs := satStep_decode ra p a assignment hRa (Derives.andR h)
  apply Derives.orE hs
  · have hprev : Derives (.eq ra C1::Γ) (.eq ra C1) := Derives.hyp (by simp)
    have hnext := Derives.impE (wcons _ hI) (Derives.andI (wcons _ (Derives.andL hw)) hprev)
    exact satStep_prior_accept rb p b assignment hnext
  · have hloc : Derives (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1)::Γ)
      (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1)) := Derives.hyp (by simp)
    have hB := Derives.impE (wcons _ (Derives.andR hw)) (Derives.andL hloc)
    exact satStep_literal_accept rb p b assignment (wcons _ hRb) hB (Derives.andR hloc)

theorem archived_weakening_local (rw ra rb p a b assignment : Term 7) :
    Archived.PrintedProvable (Archived.closeAll (weakeningLocalF rw ra rb p a b assignment)) :=
  exact_archived_transfer _ (weakening_local_source rw ra rb p a b assignment)

theorem sat_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app satStep (vars 4)))) := by
  apply Derives.impI
  let t := orT (.var 0 : Term 4) (satLiteral (.var 1) (.var 2) (.var 3))
  have he : Derives [boolForm (.var 0)] (.eq (.app satStep (vars 4)) t) := Derives.ax (Ax.term t)
  exact bool_replace _ _ (eq_symm_object he) (weak0 (bit_boolean _))
theorem sat_scan_bool : Derives [] (boolForm (appY satScan (.var 0))) :=
  z_scan_all_elim satStep (z_paid_scan_boolean satStep sat_step_boolean)

theorem sat_guard_source : Derives [] (.le (appStep satStep (appY satScan (.var 0)) (.var 0)) C1) :=
  bool_to_bound _ (Derives.impE (z_step_boolean_at satStep sat_step_boolean) sat_scan_bool)

theorem sat_even_source : Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY satScan (mul two (.var 0))) (appStep satStep (appY satScan (.var 0)) (.var 0)))) := by
  let b : Code 3 := .compose C1
  have hg : Derives [] (.le (appStep satStep (appY satScan (.var 0)) (.var 0)) (appY b (mul two (.var 0)))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) sat_guard_source
  have ha : Derives [] (embedOpen (.imp
    (.and (.not (.eq (.var 0) z)) (.le (appStep satStep (appY satScan (.var 0)) (.var 0)) (appY b (mul two (.var 0)))))
    (.eq (appY satScan (mul two (.var 0))) (appStep satStep (appY satScan (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) satStep satStep b _ (by simp [notationAxioms,satScan,b,yVar])
  apply Derives.impI
  exact Derives.impE (Derives.weak (by simp) ha) (Derives.andI (Derives.hyp (by simp [embedOpen])) (Derives.weak (by simp) hg))

theorem sat_odd_source : Derives [] (.eq (appY satScan (succ (mul two (.var 0)))) (appStep satStep (appY satScan (.var 0)) (.var 0))) := by
  let b : Code 3 := .compose C1
  have hg : Derives [] (.le (appStep satStep (appY satScan (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0))))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) sat_guard_source
  have ha : Derives [] (embedOpen (.imp
    (.le (appStep satStep (appY satScan (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0)))))
    (.eq (appY satScan (succ (mul two (.var 0)))) (appStep satStep (appY satScan (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) satStep satStep b _ (by simp [notationAxioms,satScan,b,yVar])
  exact Derives.impE ha hg

def weakScan3 {n : Nat} (p a b : Term n) : Term n := ternary weakScan p a b

-- Exact parameterized recurrence with both original comparison arguments retained.
theorem weak_args_Y3 {n : Nat} (p a b : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appY weakScan t) =
      weakScan3 (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t) a b := by
  unfold appY weakScan3 ternary
  change Term.app weakScan _ = Term.app weakScan _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem weak_args_step3 {n : Nat} (p a b : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appStep weakStep t u) =
      quaternary weakStep (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) u) a b := by
  unfold appStep quaternary
  change Term.app weakStep _ = Term.app weakStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem weakScan_zero3 {n : Nat} (a b : Term n) : Derives [] (.eq (weakScan3 C0 a b) C1) := by
  have h : Derives [] (.eq (appY weakScan z) C1) := scan_zero_rec weakStep
  have hs := Derives.sub (Fin.cases (C0:Term n) (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,subst,weak_args_Y3,subst_zero_hist,subst_const_zero,subst_const_one] using hs

theorem weakScan_even3 {n : Nat} (p a b : Term n) : Derives []
    (.imp (.not (.eq p C0)) (.eq (weakScan3 (mul two p) a b) (quaternary weakStep (weakScan3 p a b) p a b))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s (exact_even_rec weakStep weak_step_boolean)
  have he : scanC weakStep=weakScan := rfl
  rw [he] at hs
  simpa only [List.map_nil,subst,weak_args_Y3,weak_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem weakScan_odd3 {n : Nat} (p a b : Term n) : Derives []
    (.eq (weakScan3 (succ (mul two p)) a b) (quaternary weakStep (weakScan3 p a b) p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hsuc (u : Term 3) : substTerm s (succ u) = succ (substTerm s u) := rfl
  have hs := Derives.sub s (exact_odd_rec weakStep weak_step_boolean)
  have he : scanC weakStep=weakScan := rfl
  rw [he] at hs
  simpa only [List.map_nil,subst,weak_args_Y3,weak_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

theorem weakScan_bool3 {n : Nat} (p a b : Term n) : Derives [] (boolForm (weakScan3 p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s weak_scan_bool
  simpa only [List.map_nil,boolForm,subst,weak_args_Y3,subst_const_zero,subst_const_one,substTerm,h0,s] using hs

theorem weakScan_congr3 {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (weakScan3 p a b) (weakScan3 q a b)) := by
  let P : Form (n+1) := .eq (weaken (weakScan3 p a b)) (weakScan3 (.var 0) (weaken a) (weaken b))
  have hp (t : Term n) : instanceOf P t = .eq (weakScan3 p a b) (weakScan3 t a b) := by
    unfold P instanceOf subst weakScan3
    rw [subst_weaken_term,subst_ternary,subst_weaken_term,subst_weaken_term]; rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

-- Exact half-recursion when the actual paid clock is nonzero.
theorem weakScan_half3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (weakScan3 q a b) (quaternary weakStep (weakScan3 (ms q one) a b) (ms q one) a b)) := by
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
    exact eq_trans_obj (weakScan_congr3 _ _ _ _ he) (Derives.impE (weak0 (weakScan_even3 p a b)) hne)
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    exact eq_trans_obj (weakScan_congr3 _ _ _ _ he) (weak0 (weakScan_odd3 p a b))

def satScan3 {n : Nat} (p a b : Term n) : Term n := ternary satScan p a b

-- Exact parameterized recurrence with both original comparison arguments retained.
theorem sat_args_Y3 {n : Nat} (p a b : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appY satScan t) =
      satScan3 (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t) a b := by
  unfold appY satScan3 ternary
  change Term.app satScan _ = Term.app satScan _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem sat_args_step3 {n : Nat} (p a b : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appStep satStep t u) =
      quaternary satStep (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) u) a b := by
  unfold appStep quaternary
  change Term.app satStep _ = Term.app satStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem satScan_zero3 {n : Nat} (a b : Term n) : Derives [] (.eq (satScan3 C0 a b) C0) := by
  have h : Derives [] (.eq (appY satScan z) C0) := scanZ_zero_rec satStep
  have hs := Derives.sub (Fin.cases (C0:Term n) (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,subst,sat_args_Y3,subst_zero_hist,subst_const_zero,subst_const_one] using hs

theorem satScan_even3 {n : Nat} (p a b : Term n) : Derives []
    (.imp (.not (.eq p C0)) (.eq (satScan3 (mul two p) a b) (quaternary satStep (satScan3 p a b) p a b))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s sat_even_source
  simpa only [List.map_nil,subst,sat_args_Y3,sat_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem satScan_odd3 {n : Nat} (p a b : Term n) : Derives []
    (.eq (satScan3 (succ (mul two p)) a b) (quaternary satStep (satScan3 p a b) p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hsuc (u : Term 3) : substTerm s (succ u) = succ (substTerm s u) := rfl
  have hs := Derives.sub s sat_odd_source
  simpa only [List.map_nil,subst,sat_args_Y3,sat_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

theorem satScan_bool3 {n : Nat} (p a b : Term n) : Derives [] (boolForm (satScan3 p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s sat_scan_bool
  simpa only [List.map_nil,boolForm,subst,sat_args_Y3,subst_const_zero,subst_const_one,substTerm,h0,s] using hs

theorem satScan_congr3 {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (satScan3 p a b) (satScan3 q a b)) := by
  let P : Form (n+1) := .eq (weaken (satScan3 p a b)) (satScan3 (.var 0) (weaken a) (weaken b))
  have hp (t : Term n) : instanceOf P t = .eq (satScan3 p a b) (satScan3 t a b) := by
    unfold P instanceOf subst satScan3
    rw [subst_weaken_term,subst_ternary,subst_weaken_term,subst_weaken_term]; rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

-- Exact half-recursion when the actual paid clock is nonzero.
theorem satScan_half3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (satScan3 q a b) (quaternary satStep (satScan3 (ms q one) a b) (ms q one) a b)) := by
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
    exact eq_trans_obj (satScan_congr3 _ _ _ _ he) (Derives.impE (weak0 (satScan_even3 p a b)) hne)
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    exact eq_trans_obj (satScan_congr3 _ _ _ _ he) (weak0 (satScan_odd3 p a b))

-- Full same-paid-clock weakening assignment soundness, actual open PIND.
def weakeningInv {n : Nat} (p a b assignment : Term n) : Form n :=
  .imp (.and (.eq (weakScan3 p a b) C1) (.eq (satScan3 p a assignment) C1))
       (.eq (satScan3 p b assignment) C1)

theorem weakeningInv_base {n : Nat} (a b assignment : Term n) :
    Derives [] (weakeningInv C0 a b assignment) := by
  apply Derives.impI
  have h : Derives [.and (.eq (weakScan3 C0 a b) C1) (.eq (satScan3 C0 a assignment) C1)]
      (.and (.eq (weakScan3 C0 a b) C1) (.eq (satScan3 C0 a assignment) C1)) := Derives.hyp (by simp)
  exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (weak0 (satScan_zero3 a assignment))) (Derives.andR h)))

theorem weakeningInv_half {n : Nat} (q a b assignment : Term n) :
    Derives [] (.imp (weakeningInv (ms q one) a b assignment) (weakeningInv q a b assignment)) := by
  apply Derives.impI; apply Derives.impI
  let p := ms q one
  let rw := weakScan3 p a b
  let ra := satScan3 p a assignment
  let rb := satScan3 p b assignment
  let head : Form n := .and (.eq (weakScan3 q a b) C1) (.eq (satScan3 q a assignment) C1)
  let Γ : List (Form n) := [head,weakeningInv p a b assignment]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hi : Derives Γ (weakeningInv p a b assignment) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hz := eq_trans_obj (satScan_congr3 q C0 a assignment he) (weak0 (satScan_zero3 a assignment))
    exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hz) (wcons _ (Derives.andR h))))
  · let Δ := (.not (.eq q C0))::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hw := weakScan_half3 q a b hn
    have ha := satScan_half3 q a assignment hn
    have hb := satScan_half3 q b assignment hn
    have hW : Derives Δ (.eq (quaternary weakStep rw p a b) C1) := eq_trans_obj (eq_symm_object hw) (wcons _ (Derives.andL h))
    have hA : Derives Δ (.eq (quaternary satStep ra p a assignment) C1) := eq_trans_obj (eq_symm_object ha) (wcons _ (Derives.andR h))
    have hB := Derives.impE (Derives.impE (Derives.impE (Derives.impE (Derives.impE
      (weak0 (weakening_local_source rw ra rb p a b assignment))
      (weak0 (weakScan_bool3 p a b))) (weak0 (satScan_bool3 p a assignment))) (weak0 (satScan_bool3 p b assignment)))
      (wcons _ hi)) (Derives.andI hW hA)
    exact eq_trans_obj hb hB

def weakeningInvOpen : OpenFormula 4 :=
  .imp (.and (.eq (weakScan3 (.var 0) (.var 1) (.var 2)) C1)
             (.eq (satScan3 (.var 0) (.var 1) (.var 3)) C1))
       (.eq (satScan3 (.var 0) (.var 2) (.var 3)) C1)

theorem weakeningPIND_base : Derives [] (pindBase weakeningInvOpen) := by
  have hh := weakeningInv_base (.var 0 : Term 3) (.var 1) (.var 2)
  simpa only [pindBase,weakeningInvOpen,weakeningInv,embedOpen,instanceOf,subst,weakScan3,satScan3,
    subst_ternary,subst_const_one,substTerm,plug] using hh

theorem weakeningPIND_step : Derives [] (.all (.imp (pindParent weakeningInvOpen) (embedOpen weakeningInvOpen))) := by
  apply Derives.allI
  have he : pindParent weakeningInvOpen = weakeningInv (ms (.var 0) one) (.var 1 : Term 4) (.var 2) (.var 3) := by
    unfold pindParent weakeningInvOpen weakeningInv weakScan3 satScan3
    simp only [embedOpen,subst,subst_ternary,subst_const_one,substTerm]; rfl
  rw [he]
  exact weakeningInv_half (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)

theorem all_paid_weakening : Derives [] (.all (embedOpen weakeningInvOpen)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction weakeningInvOpen)) weakeningPIND_base) weakeningPIND_step

theorem archived_all_paid_weakening : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen weakeningInvOpen))) :=
  exact_archived_transfer _ all_paid_weakening

#print axioms weakScan_half3
#print axioms satScan_half3
#print axioms weakeningInv_base
#print axioms weakeningInv_half
#print axioms weakeningPIND_base
#print axioms weakeningPIND_step
#print axioms all_paid_weakening
#print axioms archived_all_paid_weakening
#print axioms satStep_formula
#print axioms weakStep_formula
#print axioms weakStep_decode
#print axioms satStep_decode
#print axioms satStep_prior_accept
#print axioms satStep_literal_accept
#print axioms weakening_local_source
#print axioms archived_weakening_local
#print axioms zeroCorrect_source
#print axioms inputFlag_bool
#print axioms resFlag_bool
#print axioms weakFlag_bool
#print axioms inputFlag_decode
#print axioms resFlag_decode
#print axioms weakFlag_decode
#print axioms rowRule_source
#print axioms input_assignment_source
#print axioms archived_rowRule
#print axioms archived_input_assignment
#print axioms weak_boolean_at
#print axioms res_boolean_at
#print axioms or_congr_source
#print axioms or_ground_source
#print axioms bool_or_one
#print axioms mul_one_intro
#print axioms eqStep_formula
#print axioms eqStep_digit_result
#print axioms eq_digit_state_fwd
#print axioms eq_digit_state_back
#print axioms eqStep_branch
#print axioms eqStep_source
#print axioms eqScan_half3
#print axioms eqScan_step3
#print axioms eq_inv_base
#print axioms eq_inv_half
#print axioms all_paid_eq
#print axioms paid_eq_at
#print axioms eqCode_expand
#print axioms eqCorrect_source
#print axioms archived_eqCorrect
#print axioms goal_receipt_equality_source
#print axioms archived_goal_receipt_equality
end
end D2114
