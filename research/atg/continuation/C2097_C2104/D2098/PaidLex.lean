namespace D2098
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090
noncomputable section
set_option maxHeartbeats 4000000

def beforeLex {n : Nat} (p a b r : Term n) : Form n :=
  lexF (mspT a (lenT p)) (mspT b (lenT p)) r
def afterLex {n : Nat} (p a b r : Term n) : Form n :=
  lexF (mspT a (succT (lenT p))) (mspT b (succT (lenT p))) (quaternary lessStep r p a b)

theorem lexStep_branch {n : Nat} {Γ : List (Form n)} (u v : Bool) (p a b r : Term n)
    (ha : Derives Γ (.eq (mspT a (lenT p)) (digitT u (mspT a (succT (lenT p))))))
    (hb : Derives Γ (.eq (mspT b (lenT p)) (digitT v (mspT b (succT (lenT p))))))
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.and (.imp (beforeLex p a b r) (afterLex p a b r))
      (.imp (afterLex p a b r) (beforeLex p a b r))) := by
  let a' := mspT a (succT (lenT p)); let b' := mspT b (succT (lenT p))
  have hbitA := bit_digit_source u a (lenT p) a' ha
  have hbitB := bit_digit_source v b (lenT p) b' hb
  have hh := lessStep_digit_result u v r p a b hbitA hbitB hr
  apply Derives.andI
  · apply Derives.impI
    have h : Derives (beforeLex p a b r::Γ) (beforeLex p a b r) := Derives.hyp (by simp)
    have h1 := lex_transport _ _ r _ _ r (wcons _ ha) (wcons _ hb) (Derives.eqRefl _) h
    have h2 := lex_digit_fwd u v a' b' r h1
    exact lex_transport _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) (eq_symm_object (wcons _ hh)) h2
  · apply Derives.impI
    have h : Derives (afterLex p a b r::Γ) (afterLex p a b r) := Derives.hyp (by simp)
    have h1 := lex_transport _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) (wcons _ hh) h
    have h2 := lex_digit_back u v a' b' r h1
    exact lex_transport _ _ r _ _ r (eq_symm_object (wcons _ ha)) (eq_symm_object (wcons _ hb)) (Derives.eqRefl _) h2

theorem lexStep_source {n : Nat} {Γ : List (Form n)} (p a b r : Term n)
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.and (.imp (beforeLex p a b r) (afterLex p a b r))
      (.imp (afterLex p a b r) (beforeLex p a b r))) := by
  let i := lenT p
  let a' := mspT a (succT i); let b' := mspT b (succT i)
  have hpa : Derives Γ (.or (.eq (mspT a i) (digitT false a')) (.eq (mspT a i) (digitT true a'))) := weak0 (msp_parity_obj a i)
  have hpb : Derives Γ (.or (.eq (mspT b i) (digitT false b')) (.eq (mspT b i) (digitT true b'))) := weak0 (msp_parity_obj b i)
  apply Derives.orE hpa
  · apply Derives.orE (wcons _ hpb)
    · exact lexStep_branch false false p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
    · exact lexStep_branch false true p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
  · apply Derives.orE (wcons _ hpb)
    · exact lexStep_branch true false p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
    · exact lexStep_branch true true p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))

def scanT3 {n : Nat} (p a b : Term n) : Term n := ternary lessScan p a b
def scanLex {n : Nat} (p a b : Term n) : Form n := beforeLex p a b (scanT3 p a b)

-- Exact parameterized recurrence with both original comparison arguments retained.
theorem less_args_Y3 {n : Nat} (p a b : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appY lessScan t) =
      scanT3 (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t) a b := by
  unfold appY scanT3 ternary
  change Term.app lessScan _ = Term.app lessScan _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem less_args_step3 {n : Nat} (p a b : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appStep lessStep t u) =
      quaternary lessStep (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) u) a b := by
  unfold appStep quaternary
  change Term.app lessStep _ = Term.app lessStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem scan_zero3 {n : Nat} (a b : Term n) : Derives [] (.eq (scanT3 C0 a b) C0) := by
  have h : Derives [] (.eq (appY lessScan z) C0) := scanZ_zero_rec lessStep
  have hs := Derives.sub (Fin.cases (C0:Term n) (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,subst,less_args_Y3,subst_zero_hist,subst_const_zero] using hs

theorem scan_even3 {n : Nat} (p a b : Term n) : Derives []
    (.imp (.not (.eq p C0)) (.eq (scanT3 (mul two p) a b) (quaternary lessStep (scanT3 p a b) p a b))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s less_even_source
  simpa only [List.map_nil,subst,less_args_Y3,less_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem scan_odd3 {n : Nat} (p a b : Term n) : Derives []
    (.eq (scanT3 (succ (mul two p)) a b) (quaternary lessStep (scanT3 p a b) p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hsuc (u : Term 3) : substTerm s (succ u) = succ (substTerm s u) := rfl
  have hs := Derives.sub s less_odd_source
  simpa only [List.map_nil,subst,less_args_Y3,less_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

theorem scan_bool3 {n : Nat} (p a b : Term n) : Derives [] (boolForm (scanT3 p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s less_scan_value_boolean
  simpa only [List.map_nil,boolForm,subst,less_args_Y3,subst_const_zero,subst_const_one,substTerm,h0,s] using hs

theorem scan_congr3 {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (scanT3 p a b) (scanT3 q a b)) := by
  let P : Form (n+1) := .eq (weaken (scanT3 p a b)) (scanT3 (.var 0) (weaken a) (weaken b))
  have hp (t : Term n) : instanceOf P t = .eq (scanT3 p a b) (scanT3 t a b) := by
    unfold P instanceOf subst scanT3
    rw [subst_weaken_term,subst_ternary,subst_weaken_term,subst_weaken_term]; rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

-- Exact half-recursion when the actual paid clock is nonzero.
theorem scan_half3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (scanT3 q a b) (quaternary lessStep (scanT3 (ms q one) a b) (ms q one) a b)) := by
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
    exact eq_trans_obj (scan_congr3 _ _ _ _ he) (Derives.impE (weak0 (scan_even3 p a b)) hne)
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    exact eq_trans_obj (scan_congr3 _ _ _ _ he) (weak0 (scan_odd3 p a b))

-- Transport a scan lex state between equal clocks.
theorem scanLex_congr {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) (h : Derives Γ (scanLex p a b)) :
    Derives Γ (scanLex q a b) := by
  have hl := unary_congr_obj .len _ _ he
  exact lex_transport _ _ _ _ _ _
    (binary_congr_right .msp a _ _ hl) (binary_congr_right .msp b _ _ hl)
    (scan_congr3 p q a b he) h

-- Complete invariant step on the actual nonzero paid clock.
theorem scan_step_lex3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.and (.imp (scanLex (ms q one) a b) (scanLex q a b))
      (.imp (scanLex q a b) (scanLex (ms q one) a b))) := by
  let p := ms q one
  let r := scanT3 p a b
  have hl : Derives Γ (.eq (lenT q) (succT (lenT p))) := by
    simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
  have hs := scan_half3 q a b hn
  have ht := lexStep_source p a b r (weak0 (scan_bool3 p a b) : Derives Γ (boolForm r))
  have ha := binary_congr_right .msp a _ _ hl
  have hb := binary_congr_right .msp b _ _ hl
  apply Derives.andI
  · apply Derives.impI
    have h : Derives (scanLex p a b::Γ) (scanLex p a b) := Derives.hyp (by simp)
    have h1 := Derives.impE (Derives.andL (wcons _ ht)) h
    exact lex_transport _ _ _ _ _ _ (eq_symm_object (wcons _ ha)) (eq_symm_object (wcons _ hb)) (eq_symm_object (wcons _ hs)) h1
  · apply Derives.impI
    have h : Derives (scanLex q a b::Γ) (scanLex q a b) := Derives.hyp (by simp)
    have h1 := lex_transport _ _ _ _ _ _ (wcons _ ha) (wcons _ hb) (wcons _ hs) h
    exact Derives.impE (Derives.andR (wcons _ ht)) h1

def lexInv {n : Nat} (p a b : Term n) : Form n :=
  .and (.imp (strictF a b) (scanLex p a b)) (.imp (scanLex p a b) (strictF a b))

theorem zero_one_false {n : Nat} {Γ : List (Form n)} (h : Derives Γ (.eq (C0:Term n) C1)) : Derives Γ .falsum := by
  have hz := Derives.sub (Fin.elim0 : Sub 0 n) zero_ne_one_object
  have hn : Derives [] (.not (.eq (C0:Term n) C1)) := by
    simpa only [List.map_nil,subst,subst_const_zero,subst_const_one] using hz
  exact Derives.notE (weak0 hn) h

theorem lex_base_fwd {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (strictF a b)) : Derives Γ (scanLex C0 a b) := by
  have ha := eq_trans_obj (binary_congr_right .msp a (lenT C0) C0 (len_zero_obj)) (msp_zero_obj a)
  have hb := eq_trans_obj (binary_congr_right .msp b (lenT C0) C0 (len_zero_obj)) (msp_zero_obj b)
  have hs := scan_zero3 a b
  exact lex_transport _ _ _ _ _ _ (eq_symm_object (weak0 ha)) (eq_symm_object (weak0 hb))
    (eq_symm_object (weak0 hs)) (lex_of_strict a b C0 h)

theorem lex_base_back {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (scanLex C0 a b)) : Derives Γ (strictF a b) := by
  have ha := eq_trans_obj (binary_congr_right .msp a (lenT C0) C0 (len_zero_obj)) (msp_zero_obj a)
  have hb := eq_trans_obj (binary_congr_right .msp b (lenT C0) C0 (len_zero_obj)) (msp_zero_obj b)
  have hs := scan_zero3 a b
  have ht : Derives Γ (lexF a b C0) := lex_transport _ _ _ _ _ _ (weak0 ha) (weak0 hb) (weak0 hs) h
  apply Derives.orE ht
  · exact Derives.hyp (by simp)
  · have hbad : Derives (.and (.eq a b) (.eq C0 C1)::Γ) (.and (.eq a b) (.eq C0 C1)) := Derives.hyp (by simp)
    exact Derives.falseE (zero_one_false (Derives.andR hbad))

theorem lex_inv_base {n : Nat} (a b : Term n) : Derives [] (lexInv C0 a b) := by
  apply Derives.andI <;> apply Derives.impI
  · exact lex_base_fwd a b (Derives.hyp (by simp))
  · exact lex_base_back a b (Derives.hyp (by simp))

theorem lex_inv_half {n : Nat} (p a b : Term n) :
    Derives [] (.imp (lexInv (ms p one) a b) (lexInv p a b)) := by
  apply Derives.impI
  let q := ms p one
  have hi : Derives [lexInv q a b] (lexInv q a b) := Derives.hyp (by simp)
  apply Derives.orE (weak0 (em_obj (.eq p C0)))
  · let Γ : List (Form n) := [.eq p C0, lexInv q a b]
    have he : Derives Γ (.eq p C0) := Derives.hyp (by simp [Γ])
    apply Derives.andI <;> apply Derives.impI
    · exact scanLex_congr C0 p a b (eq_symm_object (wcons _ he)) (lex_base_fwd a b (Derives.hyp (by simp)))
    · exact lex_base_back a b (scanLex_congr p C0 a b (wcons _ he) (Derives.hyp (by simp)))
  · let Γ : List (Form n) := [.not (.eq p C0),lexInv q a b]
    have hn : Derives Γ (.not (.eq p C0)) := Derives.hyp (by simp [Γ])
    have hs := scan_step_lex3 p a b hn
    have hh : Derives Γ (lexInv q a b) := wcons _ hi
    apply Derives.andI <;> apply Derives.impI
    · have ht : Derives (strictF a b::Γ) (strictF a b) := Derives.hyp (by simp)
      have h1 := Derives.impE (Derives.andL (wcons _ hh)) ht
      exact Derives.impE (Derives.andL (wcons _ hs)) h1
    · have ht : Derives (scanLex p a b::Γ) (scanLex p a b) := Derives.hyp (by simp)
      have h1 := Derives.impE (Derives.andR (wcons _ hs)) ht
      exact Derives.impE (Derives.andR (wcons _ hh)) h1

def strictOpen {n : Nat} (a b : Term n) : OpenFormula n := .and (.le a b) (.not (.eq a b))
def lexOpen {n : Nat} (a b r : Term n) : OpenFormula n :=
  .or (strictOpen a b) (.and (.eq a b) (.eq r C1))
def scanLexOpen {n : Nat} (p a b : Term n) : OpenFormula n :=
  lexOpen (mspT a (lenT p)) (mspT b (lenT p)) (scanT3 p a b)
def invOpen3 : OpenFormula 3 :=
  .and (.imp (strictOpen (.var 1) (.var 2)) (scanLexOpen (.var 0) (.var 1) (.var 2)))
       (.imp (scanLexOpen (.var 0) (.var 1) (.var 2)) (strictOpen (.var 1) (.var 2)))

theorem inv3_base : Derives [] (pindBase invOpen3) := by
  have hh := lex_inv_base (.var 0 : Term 2) (.var 1)
  simpa only [pindBase,invOpen3,scanLexOpen,lexOpen,strictOpen,embedOpen,instanceOf,subst,scanT3,
    subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,plug,lexInv,scanLex,beforeLex,lexF,strictF,mspT] using hh

theorem inv3_step : Derives [] (.all (.imp (pindParent invOpen3) (embedOpen invOpen3))) := by
  apply Derives.allI
  have he : pindParent invOpen3 = lexInv (ms (.var 0) one) (.var 1 : Term 3) (.var 2) := by
    unfold pindParent invOpen3 scanLexOpen lexOpen strictOpen lexInv scanLex beforeLex lexF strictF scanT3
    simp only [embedOpen,subst,subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,mspT]; rfl
  rw [he]
  exact lex_inv_half (.var 0 : Term 3) (.var 1) (.var 2)

theorem all_paid_lex : Derives [] (.all (embedOpen invOpen3)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction invOpen3)) inv3_base) inv3_step

theorem paid_lex_at {n : Nat} (p a b : Term n) : Derives [] (lexInv p a b) := by
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have hs := Derives.sub s all_paid_lex
  have he := Derives.allE p hs
  have hform : instanceOf (subst (liftSub s) (embedOpen invOpen3)) p = lexInv p a b := by
    unfold invOpen3 scanLexOpen lexOpen strictOpen lexInv scanLex beforeLex lexF strictF scanT3 instanceOf
    simp only [embedOpen,subst,subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,mspT]
    -- Exact substitutions at the two retained parameters.
    have h0 : liftSub s 0 = (.var 0 : Term (n+1)) := rfl
    have h1 : liftSub s 1 = weaken a := rfl
    have h2 : liftSub s 2 = weaken b := rfl
    simp only [h0,h1,h2,subst_weaken_term,substTerm,plug]; rfl
  simpa only [List.map_nil,hform] using he

-- MSP uniqueness under one extra shift, including unequal initial shift indices.
theorem tail_eq_branch {n : Nat} {Γ : List (Form n)} (u v : Bool) (a b a' b' : Term n)
    (ha : Derives Γ (.eq a (digitT u a'))) (hb : Derives Γ (.eq b (digitT v b')))
    (he : Derives Γ (.eq a b)) : Derives Γ (.eq a' b') :=
  digit_eq_tails u v a' b' (eq_trans_obj (eq_symm_object ha) (eq_trans_obj he hb))

theorem tail_eq_source {n : Nat} {Γ : List (Form n)} (a b i j : Term n)
    (he : Derives Γ (.eq (mspT a i) (mspT b j))) :
    Derives Γ (.eq (mspT a (succT i)) (mspT b (succT j))) := by
  let a' := mspT a (succT i); let b' := mspT b (succT j)
  have hpa : Derives Γ (.or (.eq (mspT a i) (digitT false a')) (.eq (mspT a i) (digitT true a'))) := weak0 (msp_parity_obj a i)
  have hpb : Derives Γ (.or (.eq (mspT b j) (digitT false b')) (.eq (mspT b j) (digitT true b'))) := weak0 (msp_parity_obj b j)
  apply Derives.orE hpa
  · apply Derives.orE (wcons _ hpb)
    · exact tail_eq_branch false false _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))
    · exact tail_eq_branch false true _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))
  · apply Derives.orE (wcons _ hpb)
    · exact tail_eq_branch true false _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))
    · exact tail_eq_branch true true _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))

def shiftMF {n : Nat} (a i : Term n) : Form n :=
  .eq (mspT (mspT a C1) i) (mspT a (succT i))
def shiftMO : OpenFormula 2 :=
  .eq (mspT (mspT (.var 1) C1) (.var 0)) (mspT (.var 1) (succT (.var 0)))
theorem shiftMO_base : BaseOpen shiftMO := by
  let a : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  let i : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let c : BaseTerm (C1 : Term 2) := BaseTerm.succ _ (fun _=>BaseTerm.zero _)
  let si : BaseTerm (succT (Term.var (0 : Fin 2))) := BaseTerm.succ _ (fun _=>i)
  have ma : BaseTerm (mspT (.var 1 : Term 2) C1) := by
    apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact a
    · exact c
  apply BaseOpen.eq
  · apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact ma
    · exact i
  · apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact a
    · exact si

theorem shiftM_base {n : Nat} (a : Term n) : Derives [] (shiftMF a C0) := msp_zero_obj (mspT a C1)
theorem shiftM_step {n : Nat} (a i : Term n) :
    Derives [] (.imp (shiftMF a i) (shiftMF a (succT i))) := by
  apply Derives.impI
  exact tail_eq_source (mspT a C1) a i (succT i) (Derives.hyp (by simp [shiftMF]))

theorem shiftM_closed : Derives [] (.all (embedOpen shiftMO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction shiftMO shiftMO_base)) ?_) ?_
  · simpa only [pindBase,shiftMO,shiftMF,embedOpen,instanceOf,subst,subst_binary,subst_const_one,subst_succT,substTerm,plug,mspT] using shiftM_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [shiftMO,shiftMF,embedOpen,sindStep,subst,subst_binary,subst_const_one,subst_succT,substTerm,mspT] using shiftM_step (.var 1 : Term 2) (.var 0)

theorem shiftM_source {n : Nat} (a i : Term n) : Derives [] (shiftMF a i) := by
  have hs := Derives.sub (fun _=>a) shiftM_closed
  have he := Derives.allE i hs
  simpa only [List.map_nil,shiftMO,shiftMF,embedOpen,subst,instanceOf,subst_binary,subst_const_one,subst_succT,substTerm,mspT,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

-- Self-saturation at exactly the physical bit length: actual open PIND.
def satSelfF {n : Nat} (a : Term n) : Form n := .eq (mspT a (lenT a)) C0
def satSelfO : OpenFormula 1 := .eq (mspT (.var 0) (lenT (.var 0))) C0

theorem satSelf_base : Derives [] (satSelfF (C0:Term 0)) :=
  eq_trans_obj (binary_congr_right .msp C0 (lenT C0) C0 len_zero_obj) (msp_zero_obj C0)

theorem satSelf_step {n : Nat} (a : Term n) :
    Derives [] (.imp (satSelfF (ms a one)) (satSelfF a)) := by
  apply Derives.impI
  have h : Derives [satSelfF (ms a one)] (satSelfF (ms a one)) := Derives.hyp (by simp)
  apply Derives.orE (weak0 (em_obj (.eq a C0)))
  · have hz : Derives [.eq a C0,satSelfF (ms a one)] (.eq a C0) := Derives.hyp (by simp)
    have h1 := binary_congr_left .msp a C0 (lenT a) hz
    have h2 := binary_congr_right .msp C0 (lenT a) (lenT C0) (unary_congr_obj .len _ _ hz)
    have hb := Derives.sub (Fin.elim0 : Sub 0 n) satSelf_base
    have he : Derives [] (satSelfF (C0:Term n)) := by
      simpa only [List.map_nil,satSelfF,subst,mspT,subst_binary,subst_lenT,subst_const_zero] using hb
    exact eq_trans_obj h1 (eq_trans_obj h2 (weak0 he))
  · have hn : Derives [.not (.eq a C0),satSelfF (ms a one)] (.not (.eq a C0)) := Derives.hyp (by simp)
    have hl : Derives [.not (.eq a C0),satSelfF (ms a one)] (.eq (lenT a) (succT (lenT (ms a one)))) := by
      simpa only [msT_eq] using Derives.impE (weak0 (len_half_obj a)) hn
    have hm : Derives [.not (.eq a C0),satSelfF (ms a one)] (.eq (mspT (ms a one) (lenT (ms a one))) (mspT a (succT (lenT (ms a one))))) := by
      simpa only [msT_eq,shiftMF] using (weak0 (shiftM_source a (lenT (ms a one))) : Derives [.not (.eq a C0),satSelfF (ms a one)] _)
    exact eq_trans_obj (binary_congr_right .msp a _ _ hl) (eq_trans_obj (eq_symm_object hm) (wcons _ h))

theorem satSelf_closed : Derives [] (.all (embedOpen satSelfO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction satSelfO)) ?_) ?_
  · simpa only [pindBase,satSelfO,satSelfF,embedOpen,instanceOf,subst,subst_binary,subst_lenT,subst_const_zero,substTerm,plug,mspT] using satSelf_base
  · apply Derives.allI
    have he : pindParent satSelfO = satSelfF (ms (.var 0 : Term 1) one) := by
      unfold pindParent satSelfO satSelfF
      simp only [embedOpen,subst,subst_binary,subst_lenT,subst_const_zero,substTerm,mspT]; rfl
    rw [he]; exact satSelf_step (.var 0 : Term 1)

theorem self_saturation_source {n : Nat} (a : Term n) : Derives [] (satSelfF a) := by
  have hs := Derives.sub (Fin.elim0 : Sub 0 n) satSelf_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,satSelfO,satSelfF,embedOpen,subst,instanceOf,subst_binary,subst_lenT,subst_const_zero,substTerm,mspT,liftSub,plug] using he

theorem digit_order_reflect {n : Nat} {Γ : List (Form n)} (u v : Bool) (a b : Term n)
    (h : Derives Γ (.le (digitT u a) (digitT v b))) : Derives Γ (.le a b) := by
  apply Derives.orE (weak0 (tri_source a b))
  · have h1 : Derives (strictF a b::Γ) (strictF a b) := Derives.hyp (by simp)
    exact Derives.andL h1
  · have h1 : Derives (.or (.eq a b) (strictF b a)::Γ) (.or (.eq a b) (strictF b a)) := Derives.hyp (by simp)
    apply Derives.orE h1
    · have he : Derives (.eq a b::.or (.eq a b) (strictF b a)::Γ) (.eq a b) := Derives.hyp (by simp)
      exact replace_le_right he (weak0 (refl_source a))
    · have hr : Derives (strictF b a::.or (.eq a b) (strictF b a)::Γ) (strictF b a) := Derives.hyp (by simp)
      have hd := digit_strict_source v u b a hr
      have hh := Derives.impE (weak0 (anti_source (digitT v b) (digitT u a))) (Derives.andI (Derives.andL hd) (wcons _ (wcons _ h)))
      exact Derives.falseE (Derives.notE (Derives.andR hd) hh)

theorem tail_le_branch {n : Nat} {Γ : List (Form n)} (u v : Bool) (a b a' b' : Term n)
    (ha : Derives Γ (.eq a (digitT u a'))) (hb : Derives Γ (.eq b (digitT v b')))
    (he : Derives Γ (.le a b)) : Derives Γ (.le a' b') :=
  digit_order_reflect u v _ _ (replace_le_right hb (replace_le_left ha he))

theorem tail_le_source {n : Nat} {Γ : List (Form n)} (a b i : Term n)
    (he : Derives Γ (.le (mspT a i) (mspT b i))) :
    Derives Γ (.le (mspT a (succT i)) (mspT b (succT i))) := by
  let a' := mspT a (succT i); let b' := mspT b (succT i)
  have hpa : Derives Γ (.or (.eq (mspT a i) (digitT false a')) (.eq (mspT a i) (digitT true a'))) := weak0 (msp_parity_obj a i)
  have hpb : Derives Γ (.or (.eq (mspT b i) (digitT false b')) (.eq (mspT b i) (digitT true b'))) := weak0 (msp_parity_obj b i)
  apply Derives.orE hpa
  · apply Derives.orE (wcons _ hpb)
    · exact tail_le_branch false false _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))
    · exact tail_le_branch false true _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))
  · apply Derives.orE (wcons _ hpb)
    · exact tail_le_branch true false _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))
    · exact tail_le_branch true true _ _ _ _ (Derives.hyp (by simp [a',b'])) (Derives.hyp (by simp [a',b'])) (wcons _ (wcons _ he))

def monoMF {n : Nat} (a b i : Term n) : Form n :=
  .imp (.le a b) (.le (mspT a i) (mspT b i))
def monoMO : OpenFormula 3 :=
  .imp (.le (.var 1) (.var 2)) (.le (mspT (.var 1) (.var 0)) (mspT (.var 2) (.var 0)))

theorem monoMO_base : BaseOpen monoMO := by
  have h (k : Fin 3) : BaseTerm (mspT (.var k : Term 3) (.var 0)) := by
    apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact BaseTerm.var _
    · exact BaseTerm.var _
  exact BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _)) (BaseOpen.le (h 1) (h 2))

theorem monoM_base {n : Nat} (a b : Term n) : Derives [] (monoMF a b C0) := by
  apply Derives.impI
  have h : Derives [.le a b] (.le a b) := Derives.hyp (by simp)
  exact replace_le_right (eq_symm_object (weak0 (msp_zero_obj b))) (replace_le_left (eq_symm_object (weak0 (msp_zero_obj a))) h)

theorem monoM_step {n : Nat} (a b i : Term n) :
    Derives [] (.imp (monoMF a b i) (monoMF a b (succT i))) := by
  apply Derives.impI; apply Derives.impI
  have hi : Derives [.le a b,monoMF a b i] (monoMF a b i) := Derives.hyp (by simp)
  have h : Derives [.le a b,monoMF a b i] (.le a b) := Derives.hyp (by simp)
  exact tail_le_source a b i (Derives.impE hi h)

theorem monoM_closed : Derives [] (.all (embedOpen monoMO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction monoMO monoMO_base)) ?_) ?_
  · simpa only [pindBase,monoMO,monoMF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,mspT] using monoM_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [monoMO,monoMF,embedOpen,sindStep,subst,subst_binary,substTerm,mspT] using monoM_step (.var 1 : Term 3) (.var 2) (.var 0)

theorem monoM_source {n : Nat} (a b i : Term n) : Derives [] (monoMF a b i) := by
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have hs := Derives.sub s monoM_closed
  have he := Derives.allE i hs
  have hform : instanceOf (subst (liftSub s) (embedOpen monoMO)) i = monoMF a b i := by
    unfold monoMO monoMF instanceOf
    simp only [embedOpen,subst,subst_binary,substTerm,mspT]
    have h0 : liftSub s 0 = (.var 0 : Term (n+1)) := rfl
    have h1 : liftSub s 1 = weaken a := rfl
    have h2 : liftSub s 2 = weaken b := rfl
    simp only [h0,h1,h2,subst_weaken_term,substTerm,plug]; rfl
  simpa only [List.map_nil,hform] using he

theorem saturation_dominance {n : Nat} {Γ : List (Form n)} (a q : Term n)
    (h : Derives Γ (.le a q)) : Derives Γ (.eq (mspT a (lenT q)) C0) := by
  have hm := Derives.impE (weak0 (monoM_source a q (lenT q))) h
  have hz := replace_le_right (weak0 (self_saturation_source q)) hm
  exact Derives.impE (weak0 (zeroLe_source _)) hz

-- Both operands are below their sum; actual primitive successor IND.
def addBoundsF {n : Nat} (a b : Term n) : Form n :=
  .and (.le a (addT a b)) (.le b (addT a b))
def addBoundsO : OpenFormula 2 :=
  .and (.le (.var 1) (addT (.var 1) (.var 0))) (.le (.var 0) (addT (.var 1) (.var 0)))
theorem addBoundsO_base : BaseOpen addBoundsO := by
  have h : BaseTerm (addT (.var 1 : Term 2) (.var 0)) := by
    apply BaseTerm.add; intro j; cases j using Fin.cases
    · exact BaseTerm.var _
    · exact BaseTerm.var _
  exact BaseOpen.and (BaseOpen.le (BaseTerm.var _) h) (BaseOpen.le (BaseTerm.var _) h)

theorem addBounds_base {n : Nat} (a : Term n) : Derives [] (addBoundsF a C0) :=
  Derives.andI (replace_le_right (eq_symm_object (add_zero_obj a)) (refl_source a)) (zero_le_term _)

theorem addBounds_step {n : Nat} (a b : Term n) :
    Derives [] (.imp (addBoundsF a b) (addBoundsF a (succT b))) := by
  apply Derives.impI
  have h : Derives [addBoundsF a b] (addBoundsF a b) := Derives.hyp (by simp)
  have he := eq_symm_object (weak0 (add_succ_obj a b) : Derives [addBoundsF a b] (.eq (addT a (succT b)) (succT (addT a b))))
  apply Derives.andI
  · exact replace_le_right he (mono_apply a (addT a b) (Derives.andL h))
  · have hshift := Derives.andR (weak0 (shift_source b (addT a b)) : Derives [addBoundsF a b] (shiftF b (addT a b)))
    exact replace_le_right he (Derives.impE hshift (Derives.andR h))

theorem addBounds_closed : Derives [] (.all (embedOpen addBoundsO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addBoundsO addBoundsO_base)) ?_) ?_
  · simpa only [pindBase,addBoundsO,addBoundsF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,addT] using addBounds_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [addBoundsO,addBoundsF,embedOpen,sindStep,subst,subst_binary,substTerm,addT] using addBounds_step (.var 1 : Term 2) (.var 0)

theorem addBounds_source {n : Nat} (a b : Term n) : Derives [] (addBoundsF a b) := by
  have hs := Derives.sub (fun _=>a) addBounds_closed
  have he := Derives.allE b hs
  simpa only [List.map_nil,addBoundsO,addBoundsF,embedOpen,subst,instanceOf,subst_binary,substTerm,addT,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

def lessClock {n : Nat} (a b : Term n) : Term n := succT (addT a b)

theorem lessClock_satA {n : Nat} (a b : Term n) : Derives [] (.eq (mspT a (lenT (lessClock a b))) C0) :=
  saturation_dominance a _ (mono_apply a (addT a b) (Derives.andL (addBounds_source a b)))
theorem lessClock_satB {n : Nat} (a b : Term n) : Derives [] (.eq (mspT b (lenT (lessClock a b))) C0) :=
  saturation_dominance b _ (mono_apply b (addT a b) (Derives.andR (addBounds_source a b)))

-- Actual, unchanged G2036 composition axiom at its original physical clock.
theorem lessCode_expand {n : Nat} (a b : Term n) : Derives [] (.eq (lessT a b) (scanT3 (lessClock a b) a b)) := by
  let t : Term 2 := ternary lessScan (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1)
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have ht : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub s ht
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using hs
  have hterm : substTerm s t = scanT3 (lessClock a b) a b := by
    unfold t scanT3 lessClock
    simp only [subst_ternary,subst_succT,addT,subst_binary,substTerm,h0,h1]
  rw [hterm] at hform
  exact hform

def lessCorrectF {n : Nat} (a b : Term n) : Form n :=
  .and (.imp (.eq (lessT a b) C1) (strictF a b))
       (.imp (strictF a b) (.eq (lessT a b) C1))

theorem lessCorrect_source {n : Nat} (a b : Term n) : Derives [] (lessCorrectF a b) := by
  let q := lessClock a b
  let r := scanT3 q a b
  have hx := lessClock_satA a b
  have hy := lessClock_satB a b
  have he := lessCode_expand a b
  have hi := paid_lex_at q a b
  apply Derives.andI
  · apply Derives.impI
    have h : Derives [.eq (lessT a b) C1] (.eq (lessT a b) C1) := Derives.hyp (by simp)
    have hr : Derives [.eq (lessT a b) C1] (.eq r C1) := eq_trans_obj (eq_symm_object (weak0 he)) h
    have hl : Derives [.eq (lessT a b) C1] (lexF C0 C0 r) := lex_eq_intro _ _ _ (Derives.eqRefl _) hr
    have ht := lex_transport _ _ _ _ _ _ (eq_symm_object (weak0 hx)) (eq_symm_object (weak0 hy)) (Derives.eqRefl _) hl
    exact Derives.impE (Derives.andR (weak0 hi)) ht
  · apply Derives.impI
    have h : Derives [strictF a b] (strictF a b) := Derives.hyp (by simp)
    have ht := Derives.impE (Derives.andL (weak0 hi)) h
    have hl : Derives [strictF a b] (lexF C0 C0 r) := lex_transport _ _ _ _ _ _ (weak0 hx) (weak0 hy) (Derives.eqRefl _) ht
    exact eq_trans_obj (weak0 he) (lex_eq_flag _ _ _ (Derives.eqRefl _) hl)

-- This closes the exact D2066 original comparator successor proof obligation.
theorem lessSucc_source : Derives [] lessSucc := by
  let a : Term 2 := .var 0
  let b : Term 2 := .var 1
  apply Derives.impI
  have h : Derives [.eq (lessT a (succT b)) C1] (.eq (lessT a (succT b)) C1) := Derives.hyp (by simp)
  have hs := Derives.impE (Derives.andL (weak0 (lessCorrect_source a (succT b)))) h
  have hb := primitive_strict_succ a b hs
  apply Derives.orE hb
  · have hh : Derives [strictF a b,.eq (lessT a (succT b)) C1] (strictF a b) := Derives.hyp (by simp)
    exact Derives.orL (Derives.impE (Derives.andR (weak0 (lessCorrect_source a b))) hh)
  · exact Derives.orR (Derives.hyp (by simp [a,b]))

theorem proof_all_paid_closed_source : Derives [] (.all (embedOpen (invOpen proofScan pIdx1 pIdx2))) :=
  proof_all_paid_source lessSucc_source
theorem goal_all_paid_closed_source : Derives [] (.all (embedOpen (invOpen goalScan gIdx1 gIdx2))) :=
  goal_all_paid_source lessSucc_source

#print axioms addBounds_source
#print axioms lessClock_satA
#print axioms lessClock_satB
#print axioms lessCode_expand
#print axioms lessCorrect_source
#print axioms lessSucc_source
#print axioms proof_all_paid_closed_source
#print axioms goal_all_paid_closed_source
#print axioms digit_order_reflect
#print axioms tail_le_source
#print axioms monoM_source
#print axioms saturation_dominance
#print axioms tail_eq_source
#print axioms shiftM_source
#print axioms satSelf_base
#print axioms satSelf_step
#print axioms self_saturation_source
#print axioms lex_inv_base
#print axioms lex_inv_half
#print axioms inv3_base
#print axioms inv3_step
#print axioms all_paid_lex
#print axioms paid_lex_at
#print axioms lexStep_branch
#print axioms lexStep_source
#print axioms scan_zero3
#print axioms scan_even3
#print axioms scan_odd3
#print axioms scan_bool3
#print axioms scan_half3
#print axioms scanLex_congr
#print axioms scan_step_lex3
end
end D2098
