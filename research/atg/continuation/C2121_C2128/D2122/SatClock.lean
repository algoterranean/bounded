namespace D2122
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114
noncomputable section
set_option maxHeartbeats 4000000

theorem twoCancel_at {n : Nat} (a : Term n) :
    Derives [] (.imp (.eq (mulT C2 a) C0) (.eq a C0)) := by
  have hs := Derives.sub (fun _=>a) two_cancel_source
  simpa only [List.map_nil,twoCancel,subst,mulT,subst_binary,subst_c2,subst_const_zero,substTerm] using hs

theorem msp_zero_next_general {n : Nat} {Γ : List (Form n)} (a i : Term n)
    (h : Derives Γ (.eq (mspT a i) C0)) : Derives Γ (.eq (mspT a (succT i)) C0) := by
  let u := mspT a (succT i)
  have hp : Derives Γ (.or (.eq (mspT a i) (mulT C2 u)) (.eq (mspT a i) (succT (mulT C2 u)))) := weak0 (msp_parity_obj a i)
  apply Derives.orE hp
  · have he : Derives (.eq (mspT a i) (mulT C2 u)::Γ) (.eq (mspT a i) (mulT C2 u)) := Derives.hyp (by simp)
    exact Derives.impE (weak0 (twoCancel_at u)) (eq_trans_obj (eq_symm_object he) (wcons _ h))
  · have he : Derives (.eq (mspT a i) (succT (mulT C2 u))::Γ) (.eq (mspT a i) (succT (mulT C2 u))) := Derives.hyp (by simp)
    exact Derives.falseE (Derives.notE (weak0 (succ_ne_zero_obj (mulT C2 u))) (eq_trans_obj (eq_symm_object he) (wcons _ h)))

theorem len_zero_back {n : Nat} {Γ : List (Form n)} (a : Term n)
    (h : Derives Γ (.eq (lenT a) C0)) : Derives Γ (.eq a C0) := by
  apply Derives.dne; apply Derives.notI
  have hn : Derives (.not (.eq a C0)::Γ) (.not (.eq a C0)) := Derives.hyp (by simp)
  have he := Derives.impE (weak0 (len_half_obj a)) hn
  exact Derives.notE (weak0 (succ_ne_zero_obj (lenT (mspT a C1)))) (eq_trans_obj (eq_symm_object he) (wcons _ h))

def beyondF {n : Nat} (a i : Term n) : Form n :=
  .imp (.le (lenT a) i) (.eq (mspT a i) C0)
def beyondO : OpenFormula 2 :=
  .imp (.le (lenT (.var 1)) (.var 0)) (.eq (mspT (.var 1) (.var 0)) C0)
theorem beyondO_base : BaseOpen beyondO := by
  let a : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  let i : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let la : BaseTerm (lenT (.var 1 : Term 2)) := BaseTerm.len _ (fun _=>a)
  have ma : BaseTerm (mspT (.var 1 : Term 2) (.var 0)) := by
    apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact a
    · exact i
  exact BaseOpen.imp (BaseOpen.le la i) (BaseOpen.eq ma (BaseTerm.zero _))

theorem beyond_base {n : Nat} (a : Term n) : Derives [] (beyondF a C0) := by
  apply Derives.impI
  have h : Derives [.le (lenT a) C0] (.le (lenT a) C0) := Derives.hyp (by simp)
  exact eq_trans_obj (weak0 (msp_zero_obj a)) (len_zero_back a (Derives.impE (weak0 (zeroLe_source (lenT a))) h))

theorem beyond_step {n : Nat} (a i : Term n) : Derives [] (.imp (beyondF a i) (beyondF a (succT i))) := by
  apply Derives.impI; apply Derives.impI
  have h : Derives [.le (lenT a) (succT i),beyondF a i] (.le (lenT a) (succT i)) := Derives.hyp (by simp)
  have hi : Derives [.le (lenT a) (succT i),beyondF a i] (beyondF a i) := Derives.hyp (by simp)
  have hs := Derives.impE (weak0 (discrete_source (lenT a) i)) h
  apply Derives.orE hs
  · exact msp_zero_next_general a i (Derives.impE (wcons _ hi) (Derives.hyp (by simp)))
  · have he : Derives [.eq (lenT a) (succT i),.le (lenT a) (succT i),beyondF a i] (.eq (lenT a) (succT i)) := Derives.hyp (by simp)
    exact eq_trans_obj (binary_congr_right .msp a (succT i) (lenT a) (eq_symm_object he)) (weak0 (self_saturation_source a))

theorem beyond_closed : Derives [] (.all (embedOpen beyondO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction beyondO beyondO_base)) ?_) ?_
  · simpa only [pindBase,beyondO,beyondF,embedOpen,instanceOf,subst,subst_binary,subst_lenT,subst_const_zero,substTerm,plug,mspT] using beyond_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [beyondO,beyondF,embedOpen,sindStep,subst,subst_binary,subst_lenT,subst_const_zero,substTerm,mspT] using beyond_step (.var 1 : Term 2) (.var 0)

theorem beyond_source {n : Nat} (a i : Term n) : Derives [] (beyondF a i) := by
  have hs := Derives.sub (fun _=>a) beyond_closed
  have he := Derives.allE i hs
  simpa only [List.map_nil,beyondO,beyondF,embedOpen,subst,instanceOf,subst_binary,subst_lenT,subst_const_zero,substTerm,mspT,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

theorem bit_positive_index {n : Nat} {Γ : List (Form n)} (a i : Term n)
    (h : Derives Γ (.eq (bitT a i) C1)) : Derives Γ (strictF i (lenT a)) := by
  have hn : Derives Γ (.not (.le (lenT a) i)) := by
    apply Derives.notI
    have hle : Derives (.le (lenT a) i::Γ) (.le (lenT a) i) := Derives.hyp (by simp)
    have hz := Derives.impE (weak0 (beyond_source a i)) hle
    have hb := eq_trans_obj (unary_congr_obj bit0Code _ _ hz) (weak0 bit_zero_ground_at)
    exact zero_one_false (eq_trans_obj (eq_symm_object hb) (wcons _ h))
  have hs : Derives Γ (totalF i (lenT a)) := weak0 (total_source i (lenT a))
  apply Derives.orE hs
  · apply Derives.andI (Derives.hyp (by simp))
    apply Derives.notI
    have he : Derives (.eq i (lenT a)::.le i (lenT a)::Γ) (.eq i (lenT a)) := Derives.hyp (by simp)
    exact Derives.notE (wcons _ (wcons _ hn)) (replace_le_right (eq_symm_object he) (weak0 (refl_source (lenT a))))
  · exact Derives.falseE (Derives.notE (wcons _ hn) (Derives.hyp (by simp)))

-- Literal address is primitive numeric index, not a modified SAT clock.
def literalMatchAt {n : Nat} (i assignment : Term n) : Term n :=
  eqBitT (unary bit0Code i) (bitT assignment (mspT i C1))
def satLiteralAt {n : Nat} (i a assignment : Term n) : Term n :=
  mulT (bitT a i) (literalMatchAt i assignment)

theorem satLiteralAt_congr {n : Nat} {Γ : List (Form n)} (i j a assignment : Term n)
    (h : Derives Γ (.eq i j)) : Derives Γ (.eq (satLiteralAt i a assignment) (satLiteralAt j a assignment)) := by
  have hi := unary_congr_obj bit0Code _ _ (binary_congr_right .msp a i j h)
  have hm := unary_congr_obj bit0Code i j h
  have hq := binary_congr_left .msp i j C1 h
  have hs := unary_congr_obj bit0Code _ _ (binary_congr_right .msp assignment (mspT i C1) (mspT j C1) hq)
  have he := eqBit_congr_source _ _ _ _ hm hs
  exact eq_trans_obj (binary_congr_left .mul _ _ _ hi) (binary_congr_right .mul _ _ _ he)

def litAcceptF {n : Nat} (p i a assignment : Term n) : Form n :=
  .imp (.and (strictF i (lenT p)) (.eq (satLiteralAt i a assignment) C1)) (.eq (satScan3 p a assignment) C1)

theorem litAccept_base {n : Nat} (i a assignment : Term n) : Derives [] (litAcceptF C0 i a assignment) := by
  apply Derives.impI
  have h : Derives [.and (strictF i (lenT C0)) (.eq (satLiteralAt i a assignment) C1)]
      (.and (strictF i (lenT C0)) (.eq (satLiteralAt i a assignment) C1)) := Derives.hyp (by simp)
  have hl := replace_le_right (weak0 len_zero_obj) (Derives.andL (Derives.andL h))
  have he := Derives.impE (weak0 (zeroLe_source i)) hl
  exact Derives.falseE (Derives.notE (Derives.andR (Derives.andL h)) (eq_trans_obj he (eq_symm_object (weak0 len_zero_obj))))

theorem litAccept_half {n : Nat} (q i a assignment : Term n) :
    Derives [] (.imp (litAcceptF (ms q one) i a assignment) (litAcceptF q i a assignment)) := by
  apply Derives.impI; apply Derives.impI
  let p := ms q one
  let head : Form n := .and (strictF i (lenT q)) (.eq (satLiteralAt i a assignment) C1)
  let Γ : List (Form n) := [head,litAcceptF p i a assignment]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hi : Derives Γ (litAcceptF p i a assignment) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hz := unary_congr_obj .len _ _ he
    have hle := replace_le_right hz (wcons _ (Derives.andL (Derives.andL h)))
    have hneq : Derives (.eq q C0::Γ) (.not (.eq i (lenT C0))) := by
      apply Derives.notI
      have hh : Derives (.eq i (lenT C0)::.eq q C0::Γ) (.eq i (lenT C0)) := Derives.hyp (by simp)
      exact Derives.notE (wcons _ (wcons _ (Derives.andR (Derives.andL h)))) (eq_trans_obj hh (eq_symm_object (wcons _ hz)))
    have hh := Derives.impE (weak0 (litAccept_base i a assignment)) (Derives.andI (Derives.andI hle hneq) (wcons _ (Derives.andR h)))
    exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (weak0 (satScan_zero3 a assignment))) hh))
  · let Δ : List (Form n) := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hl : Derives Δ (.eq (lenT q) (succT (lenT p))) := by
      simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
    have hle := replace_le_right hl (wcons _ (Derives.andL (Derives.andL h)))
    have hneq : Derives Δ (.not (.eq i (succT (lenT p)))) := by
      apply Derives.notI
      have hh : Derives (.eq i (succT (lenT p))::Δ) (.eq i (succT (lenT p))) := Derives.hyp (by simp)
      exact Derives.notE (wcons _ (wcons _ (Derives.andR (Derives.andL h)))) (eq_trans_obj hh (eq_symm_object (wcons _ hl)))
    have hs := primitive_strict_succ i (lenT p) (Derives.andI hle hneq)
    have hrec := satScan_half3 q a assignment hn
    apply Derives.orE hs
    · have ht : Derives (strictF i (lenT p)::Δ) (strictF i (lenT p)) := Derives.hyp (by simp)
      have hprev := Derives.impE (wcons _ (wcons _ hi)) (Derives.andI ht (wcons _ (wcons _ (Derives.andR h))))
      exact eq_trans_obj (wcons _ hrec) (satStep_prior_accept _ _ _ _ hprev)
    · have he : Derives (.eq i (lenT p)::Δ) (.eq i (lenT p)) := Derives.hyp (by simp)
      have hc := eq_trans_obj (eq_symm_object (satLiteralAt_congr i (lenT p) a assignment he)) (wcons _ (wcons _ (Derives.andR h)))
      have hsat : Derives (.eq i (lenT p)::Δ) (.eq (satLiteral p a assignment) C1) := hc
      have ht := bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) hsat
      exact eq_trans_obj (wcons _ hrec) (satStep_literal_accept _ _ _ _ (weak0 (satScan_bool3 p a assignment)) (Derives.andL ht) (Derives.andR ht))

def litAcceptO : OpenFormula 4 :=
  .imp (.and (strictOpen (.var 1) (lenT (.var 0))) (.eq (satLiteralAt (.var 1) (.var 2) (.var 3)) C1))
       (.eq (satScan3 (.var 0) (.var 2) (.var 3)) C1)

theorem subst_literalAt {n m : Nat} (s : Sub n m) (i a assignment : Term n) :
    substTerm s (satLiteralAt i a assignment) = satLiteralAt (substTerm s i) (substTerm s a) (substTerm s assignment) := by
  unfold satLiteralAt literalMatchAt eqBitT bitT negT xorT addT mulT succT mspT
  simp only [subst_binary,subst_unary,subst_const_one]

theorem litAccept_pind_base : Derives [] (pindBase litAcceptO) := by
  have hh := litAccept_base (.var 0 : Term 3) (.var 1) (.var 2)
  simpa only [pindBase,litAcceptO,litAcceptF,strictOpen,strictF,embedOpen,instanceOf,subst,subst_literalAt,
    satScan3,subst_ternary,subst_lenT,subst_const_one,substTerm,plug] using hh

theorem litAccept_pind_step : Derives [] (.all (.imp (pindParent litAcceptO) (embedOpen litAcceptO))) := by
  apply Derives.allI
  have he : pindParent litAcceptO = litAcceptF (ms (.var 0) one) (.var 1 : Term 4) (.var 2) (.var 3) := by
    unfold pindParent litAcceptO litAcceptF strictOpen strictF satScan3
    simp only [embedOpen,subst,subst_literalAt,subst_ternary,subst_lenT,subst_const_one,substTerm]; rfl
  rw [he]; exact litAccept_half (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)

theorem all_paid_litAccept : Derives [] (.all (embedOpen litAcceptO)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction litAcceptO)) litAccept_pind_base) litAccept_pind_step

-- Numeric selector branches may contain arbitrary paid indices, not just bits.
def numArithF {n : Nat} (a : Term n) : Form n :=
  .and (.eq (addT C0 a) a) (.and (.eq (mulT C0 a) C0) (.eq (mulT C1 a) a))
def numArithO : OpenFormula 1 :=
  .and (.eq (addT C0 (.var 0)) (.var 0))
    (.and (.eq (mulT C0 (.var 0)) C0) (.eq (mulT C1 (.var 0)) (.var 0)))

theorem numArithO_base : BaseOpen numArithO := by
  let a : BaseTerm (Term.var (0 : Fin 1)) := BaseTerm.var _
  let c0 : BaseTerm (C0 : Term 1) := BaseTerm.zero _
  let c1 : BaseTerm (C1 : Term 1) := BaseTerm.succ _ (fun _=>c0)
  have hbAdd : BaseTerm (addT C0 (.var 0 : Term 1)) := by
    apply BaseTerm.add; intro j; cases j using Fin.cases
    · exact c0
    · exact a
  have hbMul0 : BaseTerm (mulT C0 (.var 0 : Term 1)) := by
    apply BaseTerm.mul; intro j; cases j using Fin.cases
    · exact c0
    · exact a
  have hbMul1 : BaseTerm (mulT C1 (.var 0 : Term 1)) := by
    apply BaseTerm.mul; intro j; cases j using Fin.cases
    · exact c1
    · exact a
  exact BaseOpen.and (BaseOpen.eq hbAdd a) (BaseOpen.and (BaseOpen.eq hbMul0 c0) (BaseOpen.eq hbMul1 a))

theorem numArith_base : Derives [] (numArithF (C0:Term 0)) :=
  Derives.andI (add_zero_obj C0) (Derives.andI (mul_zero_obj C0) (mul_zero_obj C1))

theorem numArith_step {n : Nat} (a : Term n) : Derives [] (.imp (numArithF a) (numArithF (succT a))) := by
  apply Derives.impI
  have h : Derives [numArithF a] (numArithF a) := Derives.hyp (by simp)
  have ha := Derives.andL h
  have h0 := Derives.andL (Derives.andR h)
  have h1 := Derives.andR (Derives.andR h)
  apply Derives.andI
  · exact eq_trans_obj (weak0 (add_succ_obj C0 a)) (unary_congr_obj .succ _ _ ha)
  · apply Derives.andI
    · exact eq_trans_obj (weak0 (mul_succ_obj C0 a))
        (eq_trans_obj (weak0 (add_zero_obj (mulT C0 a))) h0)
    · have ht := eq_trans_obj (binary_congr_left .add _ _ _ h1)
          (eq_trans_obj (weak0 (add_succ_obj a C0)) (unary_congr_obj .succ _ _ (weak0 (add_zero_obj a))))
      exact eq_trans_obj (weak0 (mul_succ_obj C1 a)) ht

theorem numArith_closed : Derives [] (.all (embedOpen numArithO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction numArithO numArithO_base)) ?_) ?_
  · simpa only [pindBase,numArithO,numArithF,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_const_one,substTerm,plug,addT,mulT] using numArith_base
  · apply Derives.allI
    simpa only [numArithO,numArithF,embedOpen,sindStep,subst,subst_binary,subst_const_zero,subst_const_one,substTerm,addT,mulT] using numArith_step (.var 0 : Term 1)

theorem numArith_at {n : Nat} (a : Term n) : Derives [] (numArithF a) := by
  have hs := Derives.sub (Fin.elim0 : Sub 0 n) numArith_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,numArithO,numArithF,embedOpen,subst,instanceOf,subst_binary,subst_const_zero,subst_const_one,substTerm,addT,mulT,liftSub,plug] using he

theorem choose_numeric {n : Nat} (b : Bool) (x y : Term n) :
    Derives [] (.eq (chooseT (cv b) x y) (if b then x else y)) := by
  have h0 := Derives.andL (Derives.andR (numArith_at x))
  have h1 := Derives.andR (Derives.andR (numArith_at x))
  have h0y := Derives.andL (Derives.andR (numArith_at y))
  have h1y := Derives.andR (Derives.andR (numArith_at y))
  have hadd0 := Derives.andL (numArith_at y)
  cases b
  · have ht := eq_trans_obj (binary_congr_left .mul (negT C0) C1 y (neg_ground false)) h1y
    exact eq_trans_obj (eq_trans_obj (binary_congr_left .add _ _ _ h0) (binary_congr_right .add _ _ _ ht)) hadd0
  · have ht := eq_trans_obj (binary_congr_left .mul (negT C1) C0 y (neg_ground true)) h0y
    exact eq_trans_obj (eq_trans_obj (binary_congr_left .add _ _ _ h1) (binary_congr_right .add _ _ _ ht)) (add_zero_obj x)

theorem choose_numeric_from {n : Nat} {Γ : List (Form n)} (u : Bool) (b x y : Term n)
    (h : Derives Γ (.eq b (cv u))) :
    Derives Γ (.eq (chooseT b x y) (if u then x else y)) :=
  eq_trans_obj (choose_congr _ _ _ _ _ _ h (Derives.eqRefl _) (Derives.eqRefl _)) (weak0 (choose_numeric u x y))

-- New auxiliary witness Code only; original satScan/satCode unchanged.
-- Latest satisfied literal is written as its numeric index; prior index
-- retained if current literal false. Bound is actual paid length.
def witStep : Code 4 := .compose
  (chooseT (satLiteral (.var 1) (.var 2) (.var 3)) (lenT (.var 1)) (.var 0))
def witBound : Code 3 := .compose (lenT (.var 0))
def witScan : Code 3 := .notation (.compose C0) witStep witStep witBound
def witScanT {n : Nat} (p a assignment : Term n) : Term n := ternary witScan p a assignment
def witBoundT {n : Nat} (p a assignment : Term n) : Term n := ternary witBound p a assignment

theorem witStep_formula {n : Nat} (w p a assignment : Term n) :
    Derives [] (.eq (quaternary witStep w p a assignment)
      (chooseT (satLiteral p a assignment) (lenT p) w)) := by
  let t := chooseT (satLiteral (.var 1 : Term 4) (.var 2) (.var 3)) (lenT (.var 1)) (.var 0)
  let s : Sub 4 n := Fin.cases w (Fin.cases p (Fin.cases a (fun _=>assignment)))
  have h0 : s 0=w := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=assignment := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = chooseT (satLiteral p a assignment) (lenT p) w := by
    unfold t chooseT satLiteral literalMatch eqBitT bitT negT xorT addT mulT succT mspT lenT
    simp only [subst_binary,subst_unary,subst_const_one,substTerm,h0,h1,h2,h3]
  rw [he] at hform; exact hform

theorem witBound_formula {n : Nat} (p a assignment : Term n) :
    Derives [] (.eq (witBoundT p a assignment) (lenT p)) := by
  let t : Term 3 := lenT (.var 0)
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>assignment))
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = lenT p := rfl
  rw [he] at hform; exact hform

theorem wit_args_Y {n : Nat} (f : Code 3) (p a b : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appY f t) =
      ternary f (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t) a b := by
  unfold appY ternary
  change Term.app f _ = Term.app f _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem wit_args_step {n : Nat} (p a b : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appStep witStep t u) =
      quaternary witStep (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) u) a b := by
  unfold appStep quaternary
  change Term.app witStep _ = Term.app witStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem wit_bound_at {n : Nat} (p a assignment : Term n) :
    Derives [] (.le (witScanT p a assignment) (lenT p)) := by
  have h : Derives [] (.le (appY witScan (.var 0)) (appY witBound (.var 0))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) witStep witStep witBound (.le (appY witScan (.var 0)) (appY witBound (.var 0))) (by simp [notationAxioms,witScan,yVar])
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>assignment))
  have hs := Derives.sub s h
  have hh : Derives [] (.le (witScanT p a assignment) (witBoundT p a assignment)) := by
    simpa only [List.map_nil,subst,wit_args_Y,substTerm,s,witScanT,witBoundT] using hs
  exact replace_le_right (witBound_formula p a assignment) hh

theorem witStep_result {n : Nat} {Γ : List (Form n)} (u : Bool) (w p a assignment : Term n)
    (h : Derives Γ (.eq (satLiteral p a assignment) (cv u))) :
    Derives Γ (.eq (quaternary witStep w p a assignment) (if u then lenT p else w)) :=
  eq_trans_obj (weak0 (witStep_formula w p a assignment)) (choose_numeric_from u _ _ _ h)

theorem witStep_bound {n : Nat} {Γ : List (Form n)} (p a assignment : Term n) :
    Derives Γ (.le (quaternary witStep (witScanT p a assignment) p a assignment) (lenT p)) := by
  have hb : Derives Γ (boolForm (satLiteral p a assignment)) := weak0 (satLiteral_bool p a assignment)
  apply Derives.orE hb
  · have h : Derives (.eq (satLiteral p a assignment) C0::Γ) (.eq (satLiteral p a assignment) C0) := Derives.hyp (by simp)
    exact replace_le_left (eq_symm_object (witStep_result false _ _ _ _ h)) (weak0 (wit_bound_at p a assignment))
  · have h : Derives (.eq (satLiteral p a assignment) C1::Γ) (.eq (satLiteral p a assignment) C1) := Derives.hyp (by simp)
    exact replace_le_left (eq_symm_object (witStep_result true _ _ _ _ h)) (weak0 (refl_source (lenT p)))

theorem wit_even_guard : Derives [] (.imp (.and (.not (.eq (.var 0) z))
    (.le (appStep witStep (appY witScan (.var 0)) (.var 0)) (appY witBound (mul two (.var 0)))))
    (.eq (appY witScan (mul two (.var 0))) (appStep witStep (appY witScan (.var 0)) (.var 0)))) := by
  apply Derives.ax
  exact Ax.notation (.compose C0) witStep witStep witBound
    (.imp (.and (.not (.eq (.var 0) z)) (.le (appStep witStep (appY witScan (.var 0)) (.var 0)) (appY witBound (mul two (.var 0)))))
    (.eq (appY witScan (mul two (.var 0))) (appStep witStep (appY witScan (.var 0)) (.var 0))))
    (by simp [notationAxioms,witScan,yVar])

theorem wit_odd_guard : Derives [] (.imp
    (.le (appStep witStep (appY witScan (.var 0)) (.var 0)) (appY witBound (succ (mul two (.var 0)))))
    (.eq (appY witScan (succ (mul two (.var 0)))) (appStep witStep (appY witScan (.var 0)) (.var 0)))) := by
  apply Derives.ax
  exact Ax.notation (.compose C0) witStep witStep witBound
    (.imp (.le (appStep witStep (appY witScan (.var 0)) (.var 0)) (appY witBound (succ (mul two (.var 0)))))
    (.eq (appY witScan (succ (mul two (.var 0)))) (appStep witStep (appY witScan (.var 0)) (.var 0))))
    (by simp [notationAxioms,witScan,yVar])

theorem wit_even_at {n : Nat} (p a assignment : Term n) : Derives []
    (.imp (.and (.not (.eq p C0)) (.le (quaternary witStep (witScanT p a assignment) p a assignment)
      (witBoundT (mul two p) a assignment)))
      (.eq (witScanT (mul two p) a assignment) (quaternary witStep (witScanT p a assignment) p a assignment))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>assignment))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s wit_even_guard
  simpa only [List.map_nil,subst,wit_args_Y,wit_args_step,subst_mul_hist,subst_two_hist,subst_zero_hist,
    substTerm,h0,s,witScanT,witBoundT] using hs

theorem wit_odd_at {n : Nat} (p a assignment : Term n) : Derives []
    (.imp (.le (quaternary witStep (witScanT p a assignment) p a assignment)
      (witBoundT (succ (mul two p)) a assignment))
      (.eq (witScanT (succ (mul two p)) a assignment) (quaternary witStep (witScanT p a assignment) p a assignment))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>assignment))
  have h0 : s 0=p := rfl
  have hsuc (t : Term 3) : substTerm s (succ t) = succ (substTerm s t) := rfl
  have hs := Derives.sub s wit_odd_guard
  simpa only [List.map_nil,subst,wit_args_Y,wit_args_step,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,
    substTerm,h0,s,witScanT,witBoundT] using hs

theorem wit_congr {n : Nat} {Γ : List (Form n)} (p q a assignment : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (witScanT p a assignment) (witScanT q a assignment)) := by
  let P : Form (n+1) := .eq (weaken (witScanT p a assignment)) (witScanT (.var 0) (weaken a) (weaken assignment))
  have hp (t : Term n) : instanceOf P t = .eq (witScanT p a assignment) (witScanT t a assignment) := by
    unfold P instanceOf subst witScanT
    rw [subst_weaken_term,subst_ternary,subst_weaken_term,subst_weaken_term]; rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

theorem wit_half_at {n : Nat} {Γ : List (Form n)} (q a assignment : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (witScanT q a assignment)
      (quaternary witStep (witScanT (ms q one) a assignment) (ms q one) a assignment)) := by
  let p := ms q one
  let even := mul two p; let odd := succ even
  let w := quaternary witStep (witScanT p a assignment) p a assignment
  have hl : Derives Γ (.eq (lenT q) (succT (lenT p))) := by
    simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
  have hb : Derives Γ (.le w (lenT q)) := replace_le_right (eq_symm_object hl) (mono_apply w (lenT p) (witStep_bound p a assignment))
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
    have heLen := unary_congr_obj .len _ _ he
    have hguard : Derives (.eq q even::Γ) (.le w (witBoundT even a assignment)) :=
      replace_le_right (eq_symm_object (weak0 (witBound_formula even a assignment))) (replace_le_right heLen (wcons _ hb))
    exact eq_trans_obj (wit_congr _ _ _ _ he) (Derives.impE (weak0 (wit_even_at p a assignment)) (Derives.andI hne hguard))
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    have heLen := unary_congr_obj .len _ _ he
    have hguard : Derives (.eq q odd::Γ) (.le w (witBoundT odd a assignment)) :=
      replace_le_right (eq_symm_object (weak0 (witBound_formula odd a assignment))) (replace_le_right heLen (wcons _ hb))
    exact eq_trans_obj (wit_congr _ _ _ _ he) (Derives.impE (weak0 (wit_odd_at p a assignment)) hguard)

theorem strict_transport {n : Nat} {Γ : List (Form n)} (a b a' b' : Term n)
    (ha : Derives Γ (.eq a a')) (hb : Derives Γ (.eq b b'))
    (h : Derives Γ (strictF a b)) : Derives Γ (strictF a' b') := by
  apply Derives.andI
  · exact replace_le_right hb (replace_le_left ha (Derives.andL h))
  · apply Derives.notI
    have he : Derives (.eq a' b'::Γ) (.eq a' b') := Derives.hyp (by simp)
    exact Derives.notE (wcons _ (Derives.andR h)) (eq_trans_obj (wcons _ ha) (eq_trans_obj he (eq_symm_object (wcons _ hb))))

theorem strict_next_right {n : Nat} {Γ : List (Form n)} (a b : Term n) (h : Derives Γ (strictF a b)) :
    Derives Γ (strictF a (succT b)) := by
  have hc := mono_apply (succT a) b (succ_le_intro a b (Derives.andL h) (Derives.andR h))
  exact Derives.andI (succ_le_lower _ _ hc) (succ_le_neq _ _ hc)

theorem strict_self_succ {n : Nat} {Γ : List (Form n)} (a : Term n) : Derives Γ (strictF a (succT a)) :=
  Derives.andI (mono_apply a a (weak0 (refl_source a))) (self_ne_succ a (weak0 (refl_source a)))

def witInv {n : Nat} (p a assignment : Term n) : Form n :=
  .imp (.eq (satScan3 p a assignment) C1)
    (.and (strictF (witScanT p a assignment) (lenT p)) (.eq (satLiteralAt (witScanT p a assignment) a assignment) C1))

theorem wit_inv_base {n : Nat} (a assignment : Term n) : Derives [] (witInv C0 a assignment) := by
  apply Derives.impI
  have h : Derives [.eq (satScan3 C0 a assignment) C1] (.eq (satScan3 C0 a assignment) C1) := Derives.hyp (by simp)
  exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (weak0 (satScan_zero3 a assignment))) h))

theorem wit_inv_half {n : Nat} (q a assignment : Term n) :
    Derives [] (.imp (witInv (ms q one) a assignment) (witInv q a assignment)) := by
  apply Derives.impI; apply Derives.impI
  let p := ms q one
  let w := witScanT p a assignment
  let head : Form n := .eq (satScan3 q a assignment) C1
  let Γ : List (Form n) := [head,witInv p a assignment]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hi : Derives Γ (witInv p a assignment) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hz := eq_trans_obj (satScan_congr3 q C0 a assignment he) (weak0 (satScan_zero3 a assignment))
    exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hz) (wcons _ h)))
  · let Δ : List (Form n) := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hl : Derives Δ (.eq (lenT q) (succT (lenT p))) := by
      simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
    have hw := wit_half_at q a assignment hn
    have hs := satScan_half3 q a assignment hn
    have ha : Derives Δ (.eq (quaternary satStep (satScan3 p a assignment) p a assignment) C1) :=
      eq_trans_obj (eq_symm_object hs) (wcons _ h)
    have hb : Derives Δ (boolForm (satLiteral p a assignment)) := weak0 (satLiteral_bool _ _ _)
    apply Derives.orE hb
    · let E : List (Form n) := .eq (satLiteral p a assignment) C0::Δ
      have h0 : Derives E (.eq (satLiteral p a assignment) C0) := Derives.hyp (by simp [E])
      have hw' : Derives E (.eq (witScanT q a assignment) w) :=
        eq_trans_obj (wcons _ hw) (witStep_result false w p a assignment h0)
      have hde : Derives E (.or (.eq (satScan3 p a assignment) C1) (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1))) := satStep_decode (satScan3 p a assignment) p a assignment (weak0 (satScan_bool3 p a assignment)) (wcons _ ha)
      have hprev : Derives E (.eq (satScan3 p a assignment) C1) := by
        apply Derives.orE hde
        · exact Derives.hyp (by simp)
        · have ht : Derives (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1)::E)
              (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1)) := Derives.hyp (by simp)
          have hh : Derives (.and (.eq (bitT a (lenT p)) C1) (.eq (literalMatch p assignment) C1)::E)
            (.eq (satLiteral p a assignment) C1) := mul_one_intro _ _ (Derives.andL ht) (Derives.andR ht)
          exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (wcons _ h0)) hh))
      have hval := Derives.impE (wcons _ (wcons _ hi)) hprev
      have hlt := strict_next_right _ _ (Derives.andL hval)
      exact Derives.andI
        (strict_transport _ _ _ _ (eq_symm_object hw') (eq_symm_object (wcons _ hl)) hlt)
        (eq_trans_obj (satLiteralAt_congr _ _ _ _ hw') (Derives.andR hval))
    · let E : List (Form n) := .eq (satLiteral p a assignment) C1::Δ
      have h1 : Derives E (.eq (satLiteral p a assignment) C1) := Derives.hyp (by simp [E])
      have hw' : Derives E (.eq (witScanT q a assignment) (lenT p)) :=
        eq_trans_obj (wcons _ hw) (witStep_result true w p a assignment h1)
      exact Derives.andI
        (strict_transport _ _ _ _ (eq_symm_object hw') (eq_symm_object (wcons _ hl)) (strict_self_succ (lenT p)))
        (eq_trans_obj (satLiteralAt_congr _ _ _ _ hw') h1)

def witInvO : OpenFormula 3 :=
  .imp (.eq (satScan3 (.var 0) (.var 1) (.var 2)) C1)
    (.and (strictOpen (witScanT (.var 0) (.var 1) (.var 2)) (lenT (.var 0)))
      (.eq (satLiteralAt (witScanT (.var 0) (.var 1) (.var 2)) (.var 1) (.var 2)) C1))

theorem witPIND_base : Derives [] (pindBase witInvO) := by
  have hh := wit_inv_base (.var 0 : Term 2) (.var 1)
  simpa only [pindBase,witInvO,witInv,strictOpen,strictF,embedOpen,instanceOf,subst,subst_literalAt,
    satScan3,witScanT,subst_ternary,subst_lenT,subst_const_one,substTerm,plug] using hh

theorem witPIND_step : Derives [] (.all (.imp (pindParent witInvO) (embedOpen witInvO))) := by
  apply Derives.allI
  have he : pindParent witInvO = witInv (ms (.var 0) one) (.var 1 : Term 3) (.var 2) := by
    unfold pindParent witInvO witInv strictOpen strictF satScan3 witScanT
    simp only [embedOpen,subst,subst_literalAt,subst_ternary,subst_lenT,subst_const_one,substTerm]; rfl
  rw [he]; exact wit_inv_half (.var 0 : Term 3) (.var 1) (.var 2)

theorem all_paid_witness : Derives [] (.all (embedOpen witInvO)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction witInvO)) witPIND_base) witPIND_step

theorem paid_witness_at {n : Nat} (p a assignment : Term n) : Derives [] (witInv p a assignment) := by
  have hh : Derives [] (embedOpen witInvO) := reopen_first _ all_paid_witness
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>assignment))
  have h0 : s 0=p := rfl
  have h1 : s 1=a := rfl
  have h2 : s 2=assignment := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,witInvO,witInv,strictOpen,strictF,embedOpen,subst,subst_literalAt,
    satScan3,witScanT,subst_ternary,subst_lenT,subst_const_one,substTerm,h0,h1,h2] using hs

theorem litAccept_at {n : Nat} (p i a assignment : Term n) : Derives [] (litAcceptF p i a assignment) := by
  have hh : Derives [] (embedOpen litAcceptO) := reopen_first _ all_paid_litAccept
  let s : Sub 4 n := Fin.cases p (Fin.cases i (Fin.cases a (fun _=>assignment)))
  have h0 : s 0=p := rfl
  have h1 : s 1=i := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=assignment := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,litAcceptO,litAcceptF,strictOpen,strictF,embedOpen,subst,subst_literalAt,
    satScan3,subst_ternary,subst_lenT,subst_const_one,substTerm,h0,h1,h2,h3] using hs

theorem satCode_expand {n : Nat} (a assignment : Term n) :
    Derives [] (.eq (binary satCode a assignment) (satScan3 a a assignment)) := by
  let t : Term 2 := ternary satScan (.var 0) (.var 0) (.var 1)
  let s : Sub 2 n := Fin.cases a (fun _=>assignment)
  have h0 : s 0=a := rfl
  have h1 : s 1=assignment := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = satScan3 a a assignment := by unfold t satScan3; simp only [subst_ternary,substTerm,h0,h1]
  rw [he] at hform; exact hform

-- Clock transport of any actual accepting satScan to its original satCode.
theorem satClock_transport {n : Nat} (p a assignment : Term n) :
    Derives [] (.imp (.eq (satScan3 p a assignment) C1) (.eq (binary satCode a assignment) C1)) := by
  apply Derives.impI
  let Γ : List (Form n) := [.eq (satScan3 p a assignment) C1]
  have h : Derives Γ (.eq (satScan3 p a assignment) C1) := Derives.hyp (by simp [Γ])
  let i := witScanT p a assignment
  have hw := Derives.impE (weak0 (paid_witness_at p a assignment)) h
  have hL : Derives Γ (.eq (satLiteralAt i a assignment) C1) := Derives.andR hw
  have hb := bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) hL
  have hidx := bit_positive_index a i (Derives.andL hb)
  have ht := Derives.impE (weak0 (litAccept_at a i a assignment)) (Derives.andI hidx hL)
  exact eq_trans_obj (weak0 (satCode_expand a assignment)) ht

theorem weakCode_expand {n : Nat} (a b : Term n) : Derives [] (.eq (binary weakCode a b) (weakScan3 a a b)) := by
  let t : Term 2 := ternary weakScan (.var 0) (.var 0) (.var 1)
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = weakScan3 a a b := by unfold t weakScan3; simp only [subst_ternary,substTerm,h0,h1]
  rw [he] at hform; exact hform

theorem paid_weakening_at {n : Nat} (p a b assignment : Term n) : Derives [] (weakeningInv p a b assignment) := by
  have hh : Derives [] (embedOpen weakeningInvOpen) := reopen_first _ all_paid_weakening
  let s : Sub 4 n := Fin.cases p (Fin.cases a (Fin.cases b (fun _=>assignment)))
  have h0 : s 0=p := rfl
  have h1 : s 1=a := rfl
  have h2 : s 2=b := rfl
  have h3 : s 3=assignment := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,weakeningInvOpen,weakeningInv,embedOpen,subst,weakScan3,satScan3,
    subst_ternary,subst_const_one,substTerm,h0,h1,h2,h3] using hs

def weakeningCodeF {n : Nat} (a b assignment : Term n) : Form n :=
  .imp (.and (.eq (binary weakCode a b) C1) (.eq (binary satCode a assignment) C1)) (.eq (binary satCode b assignment) C1)

theorem weakeningCode_source {n : Nat} (a b assignment : Term n) : Derives [] (weakeningCodeF a b assignment) := by
  apply Derives.impI
  let Γ : List (Form n) := [.and (.eq (binary weakCode a b) C1) (.eq (binary satCode a assignment) C1)]
  have h : Derives Γ (.and (.eq (binary weakCode a b) C1) (.eq (binary satCode a assignment) C1)) := Derives.hyp (by simp [Γ])
  have h1 := eq_trans_obj (eq_symm_object (weak0 (weakCode_expand a b))) (Derives.andL h)
  have h2 := eq_trans_obj (eq_symm_object (weak0 (satCode_expand a assignment))) (Derives.andR h)
  have ht := Derives.impE (weak0 (paid_weakening_at a a b assignment)) (Derives.andI h1 h2)
  exact Derives.impE (weak0 (satClock_transport a b assignment)) ht

theorem archived_weakeningCode (a b assignment : Term 3) :
    Archived.PrintedProvable (Archived.closeAll (weakeningCodeF a b assignment)) :=
  exact_archived_transfer _ (weakeningCode_source a b assignment)

-- Literal resolution semantics: actual original eqBit and survivor expression.
theorem eqBit_true_eq {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (boolForm a)) (hb : Derives Γ (boolForm b))
    (h : Derives Γ (.eq (eqBitT a b) C1)) : Derives Γ (.eq a b) := by
  have helper (u v : Bool) {Δ : List (Form n)}
      (h1 : Derives Δ (.eq a (cv u))) (h2 : Derives Δ (.eq b (cv v)))
      (h3 : Derives Δ (.eq (eqBitT a b) C1)) : Derives Δ (.eq a b) := by
    cases u <;> cases v
    · exact eq_trans_obj h1 (eq_symm_object h2)
    · have hh := eq_trans_obj (eqBit_congr_source _ _ _ _ h1 h2) (weak0 (eqBit_ground_source false true))
      exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hh) h3))
    · have hh := eq_trans_obj (eqBit_congr_source _ _ _ _ h1 h2) (weak0 (eqBit_ground_source true false))
      exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hh) h3))
    · exact eq_trans_obj h1 (eq_symm_object h2)
  apply Derives.orE ha
  · apply Derives.orE (wcons _ hb)
    · exact helper false false (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (wcons _ (wcons _ h))
    · exact helper false true (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (wcons _ (wcons _ h))
  · apply Derives.orE (wcons _ hb)
    · exact helper true false (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (wcons _ (wcons _ h))
    · exact helper true true (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (wcons _ (wcons _ h))

theorem eqCode_false_neq {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (hn : Derives Γ (.not (.eq a b))) : Derives Γ (.eq (ATG.G2036.eqT a b) C0) := by
  apply Derives.orE (weak0 (eq_boolean_at a b))
  · exact Derives.hyp (by simp)
  · have he : Derives (.eq (ATG.G2036.eqT a b) C1::Γ) (.eq (ATG.G2036.eqT a b) C1) := Derives.hyp (by simp)
    exact Derives.falseE (Derives.notE (wcons _ hn) (Derives.impE (Derives.andL (weak0 (eqCorrect_source a b))) he))

def resLeftAt {n : Nat} (i a pivot : Term n) : Term n :=
  mulT (bitT a i) (negT (ATG.G2036.eqT i pivot))
def resRightAt {n : Nat} (i b pivot : Term n) : Term n :=
  mulT (bitT b i) (negT (ATG.G2036.eqT i (flipT pivot)))
def resExpectedAt {n : Nat} (i a b pivot : Term n) : Term n := orT (resLeftAt i a pivot) (resRightAt i b pivot)
def resLiteralAt {n : Nat} (i a b result pivot : Term n) : Term n :=
  eqBitT (bitT result i) (resExpectedAt i a b pivot)

theorem resLiteral_reflect {n : Nat} {Γ : List (Form n)} (i a b result pivot : Term n)
    (h : Derives Γ (.eq (resLiteralAt i a b result pivot) C1)) :
    Derives Γ (.eq (bitT result i) (resExpectedAt i a b pivot)) :=
  eqBit_true_eq _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) h

-- A true literal of a parent survives the exact original result-mask
-- equation if its index is not the pivot removed from that parent.
theorem res_survive_left {n : Nat} {Γ : List (Form n)} (i a b result pivot assignment : Term n)
    (hr : Derives Γ (.eq (resLiteralAt i a b result pivot) C1))
    (ha : Derives Γ (.eq (satLiteralAt i a assignment) C1))
    (hn : Derives Γ (.not (.eq i pivot))) :
    Derives Γ (.eq (satLiteralAt i result assignment) C1) := by
  have hbit := bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) ha
  have hneq := eqCode_false_neq i pivot hn
  have hneg := eq_trans_obj (neg_congr _ _ hneq) (weak0 (neg_ground false))
  have hx : Derives Γ (.eq (resLeftAt i a pivot) C1) := mul_one_intro _ _ (Derives.andL hbit) hneg
  have hy : Derives Γ (boolForm (resRightAt i b pivot)) := bool_mul_obj _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _))
  have he := resLiteral_reflect i a b result pivot hr
  have h1 := eq_trans_obj he (or_accept_left _ _ hx hy)
  exact mul_one_intro _ _ h1 (Derives.andR hbit)

theorem res_survive_right {n : Nat} {Γ : List (Form n)} (i a b result pivot assignment : Term n)
    (hr : Derives Γ (.eq (resLiteralAt i a b result pivot) C1))
    (hb : Derives Γ (.eq (satLiteralAt i b assignment) C1))
    (hn : Derives Γ (.not (.eq i (flipT pivot)))) :
    Derives Γ (.eq (satLiteralAt i result assignment) C1) := by
  have hbit := bool_product_one _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) hb
  have hneq := eqCode_false_neq i (flipT pivot) hn
  have hneg := eq_trans_obj (neg_congr _ _ hneq) (weak0 (neg_ground false))
  have hx : Derives Γ (boolForm (resLeftAt i a pivot)) := bool_mul_obj _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _))
  have hy : Derives Γ (.eq (resRightAt i b pivot) C1) := mul_one_intro _ _ (Derives.andL hbit) hneg
  have he := resLiteral_reflect i a b result pivot hr
  have h1 := eq_trans_obj he (or_accept_right _ _ hx hy)
  exact mul_one_intro _ _ h1 (Derives.andR hbit)

def resStepT {n : Nat} (prior clock a b result pivot : Term n) : Term n :=
  .app resStep (Fin.cases prior (Fin.cases clock (Fin.cases a (Fin.cases b (Fin.cases result (fun _=>pivot))))))

theorem resStep_formula {n : Nat} (prior clock a b result pivot : Term n) :
    Derives [] (.eq (resStepT prior clock a b result pivot)
      (mulT prior (resLiteralAt (lenT clock) a b result pivot))) := by
  let t : Term 6 := mulT (.var 0) (resLiteralAt (lenT (.var 1)) (.var 2) (.var 3) (.var 4) (.var 5))
  let s : Sub 6 n := Fin.cases prior (Fin.cases clock (Fin.cases a (Fin.cases b (Fin.cases result (fun _=>pivot)))))
  have h0 : s 0=prior := rfl
  have h1 : s 1=clock := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=b := rfl
  have h4 : s 4=result := rfl
  have h5 : s 5=pivot := rfl
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t = mulT prior (resLiteralAt (lenT clock) a b result pivot) := by
    unfold t resLiteralAt resExpectedAt resLeftAt resRightAt eqBitT bitT negT xorT orT addT mulT succT mspT lenT flipT ATG.G2036.eqT
    simp only [xorT,addT,mulT,mspT,negT,succT,subst_succT,subst_binary,subst_unary,subst_const_one,subst_c2,substTerm,h0,h1,h2,h3,h4,h5]
  rw [he] at hform; exact hform

theorem resStep_decode {n : Nat} {Γ : List (Form n)} (prior clock a b result pivot : Term n)
    (hp : Derives Γ (boolForm prior)) (h : Derives Γ (.eq (resStepT prior clock a b result pivot) C1)) :
    Derives Γ (.and (.eq prior C1) (.eq (resLiteralAt (lenT clock) a b result pivot) C1)) := by
  have he := eq_trans_obj (eq_symm_object (weak0 (resStep_formula prior clock a b result pivot))) h
  exact bool_product_one _ _ hp (weak0 (bit_boolean _)) he

-- Exact original flipT parity and shared variable-index relation.
theorem digit_low_at {n : Nat} {Γ : List (Form n)} (e : Bool) (x a : Term n)
    (h : Derives Γ (.eq x (digitT e a))) : Derives Γ (.eq (unary bit0Code x) (cv e)) := by
  cases e
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ h) (weak0 (even_bit_source a))
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ h) (weak0 (odd_bit_source a))

theorem digit_half_at {n : Nat} {Γ : List (Form n)} (e : Bool) (x a : Term n)
    (h : Derives Γ (.eq x (digitT e a))) : Derives Γ (.eq (mspT x C1) a) := by
  let b := mspT x C1
  have hp : Derives Γ (.or (.eq x (digitT false b)) (.eq x (digitT true b))) := weak0 (parity_obj x)
  apply Derives.orE hp
  · have he : Derives (.eq x (digitT false b)::Γ) (.eq x (digitT false b)) := Derives.hyp (by simp)
    exact digit_eq_tails false e b a (eq_trans_obj (eq_symm_object he) (wcons _ h))
  · have he : Derives (.eq x (digitT true b)::Γ) (.eq x (digitT true b)) := Derives.hyp (by simp)
    exact digit_eq_tails true e b a (eq_trans_obj (eq_symm_object he) (wcons _ h))

theorem flip_digit_at {n : Nat} {Γ : List (Form n)} (e : Bool) (x a : Term n)
    (h : Derives Γ (.eq x (digitT e a))) : Derives Γ (.eq (flipT x) (digitT (!e) a)) := by
  have hhalf := digit_half_at e x a h
  have hbit := digit_low_at e x a h
  have hn := eq_trans_obj (neg_congr _ _ hbit) (weak0 (neg_ground e))
  have hm := binary_congr_right .mul C2 _ _ hhalf
  have he := eq_trans_obj (binary_congr_left .add _ _ _ hm) (binary_congr_right .add _ _ _ hn)
  cases e
  · have hh : Derives Γ (.eq (addT (mulT C2 a) C1) (succT (mulT C2 a))) := eq_trans_obj (weak0 (add_succ_obj (mulT C2 a) C0)) (unary_congr_obj .succ _ _ (weak0 (add_zero_obj (mulT C2 a))))
    exact eq_trans_obj he hh
  · exact eq_trans_obj he (weak0 (add_zero_obj (mulT C2 a)))

theorem pivot_collision_branch {n : Nat} {Γ : List (Form n)} (e : Bool) (pivot assignment a : Term n)
    (h : Derives Γ (.eq pivot (digitT e a)))
    (h1 : Derives Γ (.eq (literalMatchAt pivot assignment) C1))
    (h2 : Derives Γ (.eq (literalMatchAt (flipT pivot) assignment) C1)) : Derives Γ .falsum := by
  have hf := flip_digit_at e pivot a h
  have h0 := digit_low_at e pivot a h
  have h0' := digit_low_at (!e) (flipT pivot) a hf
  have hh := digit_half_at e pivot a h
  have hh' := digit_half_at (!e) (flipT pivot) a hf
  have hi := eq_trans_obj hh (eq_symm_object hh')
  have hbit := unary_congr_obj bit0Code _ _ (binary_congr_right .msp assignment _ _ hi)
  have he : Derives Γ (.eq (unary bit0Code pivot) (bitT assignment (mspT pivot C1))) :=
    eqBit_true_eq _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) h1
  have he' : Derives Γ (.eq (unary bit0Code (flipT pivot)) (bitT assignment (mspT (flipT pivot) C1))) :=
    eqBit_true_eq _ _ (weak0 (bit_boolean _)) (weak0 (bit_boolean _)) h2
  have bad := eq_trans_obj (eq_symm_object h0) (eq_trans_obj he (eq_trans_obj hbit (eq_trans_obj (eq_symm_object he') h0')))
  cases e
  · exact zero_one_false bad
  · exact zero_one_false (eq_symm_object bad)

theorem pivot_collision_source {n : Nat} {Γ : List (Form n)} (pivot assignment : Term n)
    (h1 : Derives Γ (.eq (literalMatchAt pivot assignment) C1))
    (h2 : Derives Γ (.eq (literalMatchAt (flipT pivot) assignment) C1)) : Derives Γ .falsum := by
  let a := mspT pivot C1
  have hp : Derives Γ (.or (.eq pivot (digitT false a)) (.eq pivot (digitT true a))) := weak0 (parity_obj pivot)
  apply Derives.orE hp
  · exact pivot_collision_branch false pivot assignment a (Derives.hyp (by simp)) (wcons _ h1) (wcons _ h2)
  · exact pivot_collision_branch true pivot assignment a (Derives.hyp (by simp)) (wcons _ h1) (wcons _ h2)

def resSurviveLeftF {n : Nat} (i a b result pivot assignment : Term n) : Form n :=
  .imp (.eq (resLiteralAt i a b result pivot) C1)
    (.imp (.eq (satLiteralAt i a assignment) C1) (.imp (.not (.eq i pivot)) (.eq (satLiteralAt i result assignment) C1)))
def resSurviveRightF {n : Nat} (i a b result pivot assignment : Term n) : Form n :=
  .imp (.eq (resLiteralAt i a b result pivot) C1)
    (.imp (.eq (satLiteralAt i b assignment) C1) (.imp (.not (.eq i (flipT pivot))) (.eq (satLiteralAt i result assignment) C1)))
def pivotCollisionF {n : Nat} (pivot assignment : Term n) : Form n :=
  .imp (.and (.eq (literalMatchAt pivot assignment) C1) (.eq (literalMatchAt (flipT pivot) assignment) C1)) .falsum

theorem resSurviveLeft_closed {n : Nat} (i a b result pivot assignment : Term n) :
    Derives [] (resSurviveLeftF i a b result pivot assignment) := by
  apply Derives.impI; apply Derives.impI; apply Derives.impI
  exact res_survive_left i a b result pivot assignment (Derives.hyp (by simp)) (Derives.hyp (by simp)) (Derives.hyp (by simp))

theorem resSurviveRight_closed {n : Nat} (i a b result pivot assignment : Term n) :
    Derives [] (resSurviveRightF i a b result pivot assignment) := by
  apply Derives.impI; apply Derives.impI; apply Derives.impI
  exact res_survive_right i a b result pivot assignment (Derives.hyp (by simp)) (Derives.hyp (by simp)) (Derives.hyp (by simp))

theorem pivotCollision_closed {n : Nat} (pivot assignment : Term n) : Derives [] (pivotCollisionF pivot assignment) := by
  apply Derives.impI
  have h : Derives [.and (.eq (literalMatchAt pivot assignment) C1) (.eq (literalMatchAt (flipT pivot) assignment) C1)]
    (.and (.eq (literalMatchAt pivot assignment) C1) (.eq (literalMatchAt (flipT pivot) assignment) C1)) := Derives.hyp (by simp)
  exact pivot_collision_source pivot assignment (Derives.andL h) (Derives.andR h)

theorem archived_resSurviveLeft (i a b result pivot assignment : Term 6) :
    Archived.PrintedProvable (Archived.closeAll (resSurviveLeftF i a b result pivot assignment)) :=
  exact_archived_transfer _ (resSurviveLeft_closed i a b result pivot assignment)
theorem archived_resSurviveRight (i a b result pivot assignment : Term 6) :
    Archived.PrintedProvable (Archived.closeAll (resSurviveRightF i a b result pivot assignment)) :=
  exact_archived_transfer _ (resSurviveRight_closed i a b result pivot assignment)
theorem archived_pivotCollision (pivot assignment : Term 2) : Archived.PrintedProvable (Archived.closeAll (pivotCollisionF pivot assignment)) :=
  exact_archived_transfer _ (pivotCollision_closed pivot assignment)

#print axioms archived_resSurviveLeft
#print axioms archived_resSurviveRight
#print axioms archived_pivotCollision
#print axioms digit_low_at
#print axioms digit_half_at
#print axioms flip_digit_at
#print axioms pivot_collision_source
#print axioms eqBit_true_eq
#print axioms eqCode_false_neq
#print axioms resLiteral_reflect
#print axioms res_survive_left
#print axioms res_survive_right
#print axioms resStep_formula
#print axioms resStep_decode
#print axioms wit_inv_half
#print axioms all_paid_witness
#print axioms paid_witness_at
#print axioms litAccept_at
#print axioms satCode_expand
#print axioms satClock_transport
#print axioms weakeningCode_source
#print axioms archived_weakeningCode
#print axioms witStep_formula
#print axioms wit_bound_at
#print axioms witStep_bound
#print axioms wit_even_at
#print axioms wit_odd_at
#print axioms wit_half_at
#print axioms numArith_at
#print axioms choose_numeric
#print axioms choose_numeric_from
#print axioms msp_zero_next_general
#print axioms len_zero_back
#print axioms beyond_source
#print axioms bit_positive_index
#print axioms satLiteralAt_congr
#print axioms litAccept_base
#print axioms litAccept_half
#print axioms all_paid_litAccept
end
end D2122
