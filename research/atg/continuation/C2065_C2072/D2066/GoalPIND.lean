import PaidPIND
namespace D2066
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058
noncomputable section

-- Actual numeral arithmetic for complement/selector.
theorem add_succ_obj {n : Nat} (a b : Term n) :
    Derives [] (.eq (addT a (succT b)) (succT (addT a b))) := by
  have h : Derives [] (embedOpen (.eq (add x (succ y)) (succ (add x y)))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (addT x (succT y)) (succT (addT x y))) := by rw [addT_eq,addT_eq]; exact h
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,subst,addT,subst_binary,subst_succT,substTerm,x,y,h0,h1] using hs

theorem add_02_obj : Derives [] (.eq (addT (C0:Term 0) C2) C2) :=
  eq_trans_obj (add_succ_obj C0 C1) (unary_congr_obj .succ _ _ add_01_obj)

theorem mul_21_obj : Derives [] (.eq (mulT (C2:Term 0) C1) C2) := by
  have h := mul_succ_obj (C2:Term 0) C0
  exact eq_trans_obj h (eq_trans_obj (binary_congr_left .add _ _ _ (mul_zero_obj C2)) add_02_obj)

theorem subst_c2 {n m : Nat} (s : Sub n m) : substTerm s (C2 : Term n) = (C2 : Term m) := by
  change substTerm s (succT C1) = succT C1
  rw [subst_succT,subst_const_one]

theorem bit_one_ground : Derives [] (.eq (unary bit0Code (C1:Term 0)) C1) := by
  have h' : Derives [] (.eq (unary bit0Code (succT (mulT C2 (.var 0 : Term 1)))) C1) := by
    rw [mulT_eq,←appY_unary]; exact bit_odd_obj
  have hs := Derives.sub (fun _=>(C0 : Term 0)) h'
  have h : Derives [] (.eq (unary bit0Code (succT (mulT C2 C0))) (C1 : Term 0)) := by
    simpa only [List.map_nil,subst,subst_unary,subst_succT,mulT,subst_binary,subst_c2,substTerm,subst_const_one] using hs
  have he : Derives [] (.eq (succT (mulT (C2:Term 0) C0)) C1) := unary_congr_obj .succ _ _ (mul_zero_obj C2)
  exact eq_trans_obj (eq_symm_object (unary_congr_obj bit0Code _ _ he)) h

theorem bit_two_ground : Derives [] (.eq (unary bit0Code (C2:Term 0)) C0) := by
  have h' : Derives [] (.imp (.not (.eq (.var 0 : Term 1) C0))
      (.eq (unary bit0Code (mulT C2 (.var 0))) C0)) := by
    rw [mulT_eq,←appY_unary]; exact bit_even_obj
  have hs := Derives.sub (fun _=>(C1:Term 0)) h'
  have h : Derives [] (.imp (.not (.eq (C1:Term 0) C0)) (.eq (unary bit0Code (mulT C2 C1)) C0)) := by
    simpa only [List.map_nil,subst,subst_unary,mulT,subst_binary,subst_c2,substTerm,subst_const_zero] using hs
  have hn : Derives [] (.not (.eq (C1:Term 0) C0)) := by
    apply Derives.notI
    exact Derives.notE (Derives.weak (by simp) zero_ne_one_object) (eq_symm_object (Derives.hyp (by simp)))
  exact eq_trans_obj (eq_symm_object (unary_congr_obj bit0Code _ _ mul_21_obj)) (Derives.impE h hn)

-- Actual arithmetic complement G2036.negT applied to a real Boolean.
theorem neg_ground {n : Nat} (c : Bool) : Derives [] (.eq (negT (cv c : Term n)) (cv (!c))) := by
  cases c
  · have hs := Derives.sub (Fin.elim0 : Sub 0 n) bit_one_ground
    simpa only [List.map_nil,subst,subst_unary,subst_const_one] using hs
  · have hs := Derives.sub (Fin.elim0 : Sub 0 n) bit_two_ground
    simpa only [List.map_nil,subst,subst_unary,subst_c2,subst_const_zero] using hs

theorem neg_congr {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (he : Derives Γ (.eq a b)) : Derives Γ (.eq (negT a) (negT b)) :=
  unary_congr_obj bit0Code _ _ (unary_congr_obj .succ _ _ he)

theorem zero_add_bit {n : Nat} (b : Bool) : Derives [] (.eq (addT C0 (cv b : Term n)) (cv b)) := by
  cases b
  · exact add_zero_obj C0
  · have hs := Derives.sub (Fin.elim0 : Sub 0 n) add_01_obj
    simpa only [List.map_nil,subst,addT,subst_binary,subst_const_zero,subst_const_one] using hs

-- Exact actual G2036 selector result on genuine Boolean values.
theorem choose_ground {n : Nat} (u v w : Bool) : Derives []
    (.eq (chooseT (cv u : Term n) (cv v) (cv w)) (cv (if u then v else w))) := by
  have h1 : Derives [] (.eq (mulT (cv u : Term n) (cv v)) (cv (u && v))) := ground_mul_bits u v
  have h2a : Derives [] (.eq (mulT (negT (cv u : Term n)) (cv w)) (mulT (cv (!u)) (cv w))) :=
    binary_congr_left .mul _ _ _ (neg_ground u)
  have h2 : Derives [] (.eq (mulT (negT (cv u : Term n)) (cv w)) (cv ((!u) && w))) :=
    eq_trans_obj h2a (ground_mul_bits (!u) w)
  have h : Derives [] (.eq (chooseT (cv u : Term n) (cv v) (cv w)) (addT (cv (u && v)) (cv ((!u) && w)))) :=
    eq_trans_obj (binary_congr_left .add _ _ _ h1) (binary_congr_right .add _ _ _ h2)
  cases u
  · exact eq_trans_obj h (zero_add_bit w)
  · exact eq_trans_obj h (add_zero_obj (cv v))

-- Selector congruence with all three real arithmetic subexpressions.
theorem choose_congr {n : Nat} {Γ : List (Form n)} (a b c a' b' c' : Term n)
    (ha : Derives Γ (.eq a a')) (hb : Derives Γ (.eq b b')) (hc : Derives Γ (.eq c c')) :
    Derives Γ (.eq (chooseT a b c) (chooseT a' b' c')) := by
  have h1 := eq_trans_obj (binary_congr_left .mul a a' b ha) (binary_congr_right .mul a' b b' hb)
  have h2 := eq_trans_obj (binary_congr_left .mul (negT a) (negT a') c (neg_congr a a' ha))
    (binary_congr_right .mul (negT a') c c' hc)
  exact eq_trans_obj (binary_congr_left .add _ _ _ h1) (binary_congr_right .add _ _ _ h2)

theorem choose_bool_branch {n : Nat} {Γ : List (Form n)} (a b c : Term n) (u v w : Bool)
    (ha : Derives Γ (.eq a (cv u))) (hb : Derives Γ (.eq b (cv v))) (hc : Derives Γ (.eq c (cv w))) :
    Derives Γ (boolForm (chooseT a b c)) :=
  bool_intro _ _ (eq_trans_obj (choose_congr _ _ _ _ _ _ ha hb hc) (Derives.weak (by simp) (choose_ground u v w)))

theorem choose_bool_obj {n : Nat} {Γ : List (Form n)} (a b c : Term n)
    (ha : Derives Γ (boolForm a)) (hb : Derives Γ (boolForm b)) (hc : Derives Γ (boolForm c)) :
    Derives Γ (boolForm (chooseT a b c)) := by
  apply Derives.orE ha
  · apply Derives.orE (wcons _ hb)
    · apply Derives.orE (wcons _ (wcons _ hc))
      · exact choose_bool_branch a b c false false false (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
      · exact choose_bool_branch a b c false false true (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
    · apply Derives.orE (wcons _ (wcons _ hc))
      · exact choose_bool_branch a b c false true false (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
      · exact choose_bool_branch a b c false true true (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
  · apply Derives.orE (wcons _ hb)
    · apply Derives.orE (wcons _ (wcons _ hc))
      · exact choose_bool_branch a b c true false false (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
      · exact choose_bool_branch a b c true false true (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
    · apply Derives.orE (wcons _ (wcons _ hc))
      · exact choose_bool_branch a b c true true false (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))
      · exact choose_bool_branch a b c true true true (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv]))

-- Actual original G2036 lessStep has selector of Boolean bit, previous
-- flag, and actual latest bit; no ordering or standard evaluation axiom.
theorem less_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app lessStep (vars 4)))) := by
  apply Derives.impI
  unfold lessStep
  let t := chooseT (eqBitT (bitT (.var 2 : Term 4) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1)))) (.var 0) (bitT (.var 3) (lenT (.var 1)))
  have hc : Derives [boolForm (.var 0)] (.eq (.app (.compose t) (vars 4)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) := choose_bool_obj _ _ _
    (Derives.weak (by simp) (bit_boolean _)) (Derives.hyp (by simp)) (Derives.weak (by simp) (bit_boolean _))
  exact bool_replace _ _ (eq_symm_object hc) hb

-- Actual zero-start scan (G2036 lessScan); all other proof structure is
-- checked anew, adapting D2058's one-start induction to the exact zero base.
def scanZ {r : Nat} (h : Code (r+2)) : Code (r+1) := .notation (.compose C0) h h (.compose C1)

theorem scanZ_zero_rec {r : Nat} (h : Code (r+2)) :
    Derives [] (.eq (appY (scanZ h) z) C0) := by
  let g : Code r := .compose C0
  let f := scanZ h
  let b : Code (r+1) := .compose C1
  have hc : Derives [] (.eq (appBase g) C0) := compose_const_obj false _
  have hb : Derives [] (.eq (appY b z) C1) := one_bound_term _
  have hg : Derives [] (.le (appBase g) (appY b z)) :=
    replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object hc) (zero_le_term C1))
  have ha : Derives [] (embedOpen (.imp (.le (appBase g) (appY b z)) (.eq (appY f z) (appBase g)))) := by
    apply Derives.ax
    exact Ax.notation g h h b _ (by simp [notationAxioms,scanZ,f,g,b,yVar])
  exact eq_trans_obj (Derives.impE ha hg) hc

theorem z_step_boolean_at {r : Nat} (h : Code (r+2))
    (stepBool : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanZ h) (.var 0)))
      (boolForm (appStep h (appY (scanZ h) (.var 0)) (.var 0)))) := by
  let s : Sub (r+2) (r+1) := Fin.cases (appY (scanZ h) (.var 0)) (Fin.cases (.var 0) (xVars r))
  have hs := Derives.sub s stepBool
  simpa only [List.map_nil,subst,subst_bool,subst_app_vars,substTerm,s,appStep] using hs

-- No order-transitivity or generic <=1 multiplication lemma. This actual
-- digit recurrence uses the precise Boolean prior assumption.
theorem z_bool_even {r : Nat} (h : Code (r+2))
    (stepBool : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanZ h) (.var 0)))
      (.imp (.not (.eq (.var 0) z)) (boolForm (appY (scanZ h) (mul two (.var 0)))))) := by
  let f := scanZ h
  let y : Term (r+1) := .var 0
  let prev := appY f y
  let next := appStep h prev y
  let b : Code (r+1) := .compose C1
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form (r+1)) := [.not (.eq y z),boolForm prev]
  have hp : Derives Γ (boolForm prev) := Derives.hyp (by simp [Γ])
  have hn : Derives Γ (.not (.eq y z)) := Derives.hyp (by simp [Γ])
  have hs : Derives Γ (boolForm next) := Derives.impE (Derives.weak (by simp) (z_step_boolean_at h stepBool)) hp
  have hg : Derives Γ (.le next (appY b (mul two y))) :=
    replace_le_right (eq_symm_object (Derives.weak (by simp) (one_bound_term _))) (bool_to_bound _ hs)
  have ax : Derives [] (embedOpen (.imp
      (.and (.not (.eq y z)) (.le next (appY b (mul two y))))
      (.eq (appY f (mul two y)) next))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) h h b _ (by simp [notationAxioms,scanZ,f,b,yVar,y,next,prev])
  have he : Derives Γ (.eq (appY f (mul two y)) next) :=
    Derives.impE (Derives.weak (by simp) ax) (Derives.andI hn hg)
  exact bool_replace _ _ (eq_symm_object he) hs

theorem z_bool_odd {r : Nat} (h : Code (r+2))
    (stepBool : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanZ h) (.var 0)))
      (boolForm (appY (scanZ h) (succ (mul two (.var 0)))))) := by
  let f := scanZ h
  let y : Term (r+1) := .var 0
  let prev := appY f y
  let next := appStep h prev y
  let b : Code (r+1) := .compose C1
  apply Derives.impI
  let Γ : List (Form (r+1)) := [boolForm prev]
  have hp : Derives Γ (boolForm prev) := Derives.hyp (by simp [Γ])
  have hs : Derives Γ (boolForm next) := Derives.impE (Derives.weak (by simp) (z_step_boolean_at h stepBool)) hp
  have hg : Derives Γ (.le next (appY b (succ (mul two y)))) :=
    replace_le_right (eq_symm_object (Derives.weak (by simp) (one_bound_term _))) (bool_to_bound _ hs)
  have ax : Derives [] (embedOpen (.imp
      (.le next (appY b (succ (mul two y))))
      (.eq (appY f (succ (mul two y))) next))) := by
    apply Derives.ax
    exact Ax.notation (.compose C0) h h b _ (by simp [notationAxioms,scanZ,f,b,yVar,y,next,prev])
  have he : Derives Γ (.eq (appY f (succ (mul two y))) next) :=
    Derives.impE (Derives.weak (by simp) ax) hg
  exact bool_replace _ _ (eq_symm_object he) hs

theorem z_sub_even {r : Nat} (h : Code (r+2)) (t : Term (r+1))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanZ h) t))
      (.imp (.not (.eq t z)) (boolForm (appY (scanZ h) (mul two t))))) := by
  have hs := Derives.sub (changeFirst t) (z_bool_even h hb)
  simpa only [List.map_nil,subst,subst_bool,subst_appY_first,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,changeFirst] using hs

theorem z_sub_odd {r : Nat} (h : Code (r+2)) (t : Term (r+1))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanZ h) t))
      (boolForm (appY (scanZ h) (succ (mul two t))))) := by
  have hs := Derives.sub (changeFirst t) (z_bool_odd h hb)
  have hsuc (a : Term (r+1)) : substTerm (changeFirst t) (succ a) = succ (substTerm (changeFirst t) a) := rfl
  simpa only [List.map_nil,subst,subst_bool,subst_appY_first,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,changeFirst] using hs

-- Actual halving step: binary parity clause yields even or odd, including
-- even zero-parent branch. Every local proof is derived using object logic.
theorem z_bool_halving {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanZ h) (ms (.var 0) one)))
      (boolForm (appY (scanZ h) (.var 0)))) := by
  let f := scanZ h
  let y : Term (r+1) := .var 0
  let t := ms y one
  let even := mul two t
  let odd := succ even
  let Γ : List (Form (r+1)) := [boolForm (appY f t)]
  have hp : Derives Γ (boolForm (appY f t)) := Derives.hyp (by simp [Γ])
  have hv : Derives [] (.or (.eq y even) (.eq y odd)) := by
    have hh := parity_obj y
    simpa only [msT_eq,mulT_eq] using hh
  apply Derives.impI
  apply Derives.orE (Derives.weak (by simp) hv)
  · let Δ := (.eq y even)::Γ
    have he : Derives Δ (.eq y even) := Derives.hyp (by simp [Δ])
    have hm : Derives Δ (.or (.eq t z) (.not (.eq t z))) := Derives.weak (by simp) (em_obj _)
    apply Derives.orE hm
    · let E := (.eq t z)::Δ
      have ht : Derives E (.eq t z) := Derives.hyp (by simp [E])
      have hy : Derives E (.eq y even) := wcons _ he
      have hc : Derives E (.eq even (mul two z)) := by
        have hc' : Derives E (.eq (mulT C2 t) (mulT C2 C0)) := binary_congr_right .mul (C2 : Term (r+1)) t C0 ht
        simpa only [mulT_eq] using hc'
      have hz : Derives E (.eq (mul two z) z) := by
        simpa only [mulT_eq] using (Derives.weak (by simp) (mul_zero_obj (C2 : Term (r+1))) : Derives E (.eq (mulT C2 C0) C0))
      have hzero := eq_trans_obj hy (eq_trans_obj hc hz)
      have hf0 : Derives E (.eq (appY f z) C0) := Derives.weak (by simp) (scanZ_zero_rec h)
      exact Derives.orL (eq_trans_obj (appY_congr f _ _ hzero) hf0)
    · let E := (.not (.eq t z))::Δ
      have ht : Derives E (.not (.eq t z)) := Derives.hyp (by simp [E])
      have hy : Derives E (.eq y even) := wcons _ he
      have hbp : Derives E (boolForm (appY f t)) := wcons _ (wcons _ hp)
      have hs : Derives E (boolForm (appY f even)) :=
        Derives.impE (Derives.impE (Derives.weak (by simp) (z_sub_even h t hb)) hbp) ht
      exact bool_replace _ _ (eq_symm_object (appY_congr f _ _ hy)) hs
  · let Δ := (.eq y odd)::Γ
    have hy : Derives Δ (.eq y odd) := Derives.hyp (by simp [Δ])
    have hbp : Derives Δ (boolForm (appY f t)) := wcons _ hp
    have hs : Derives Δ (boolForm (appY f odd)) := Derives.impE (Derives.weak (by simp) (z_sub_odd h t hb)) hbp
    exact bool_replace _ _ (eq_symm_object (appY_congr f _ _ hy)) hs

-- Actual open object formula for Boolean scan history, not a semantic lemma.
def z_scanBoolean {r : Nat} (h : Code (r+2)) : OpenFormula (r+1) :=
    .or (.eq (appY (scanZ h) (.var 0)) C0) (.eq (appY (scanZ h) (.var 0)) C1)

theorem z_scan_pind_base {r : Nat} (h : Code (r+2)) : Derives [] (pindBase (z_scanBoolean h)) := by
  have hz := Derives.sub (plug (z : Term r)) (scanZ_zero_rec h)
  apply Derives.orL
  simpa only [List.map_nil,subst,subst_const_zero,pindBase,z_scanBoolean,embedOpen,instanceOf,scanBase_sub] using hz

theorem z_scan_pind_step {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.all (.imp (pindParent (z_scanBoolean h)) (embedOpen (z_scanBoolean h)))) := by
  apply Derives.allI
  have he : pindParent (z_scanBoolean h) = boolForm (appY (scanZ h) (ms (.var 0) one)) := by
    unfold pindParent z_scanBoolean boolForm
    change subst (changeFirst (ms (.var 0) one)) _ = _
    simp only [embedOpen,subst,subst_appY_first,subst_const_zero,subst_const_one,substTerm,changeFirst]
    rfl
  rw [he]
  exact z_bool_halving h hb

theorem z_paid_scan_boolean {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.all (embedOpen (z_scanBoolean h))) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction (z_scanBoolean h))) (z_scan_pind_base h)) (z_scan_pind_step h hb)

theorem z_scan_all_elim {r : Nat} (h : Code (r+2))
    (hu : Derives [] (.all (embedOpen (z_scanBoolean h)))) :
    Derives [] (boolForm (appY (scanZ h) (.var 0))) := by
  have hs := Derives.sub (shiftSub r) hu
  have he := Derives.allE (.var 0) hs
  have hterm : substTerm (plug (.var 0))
      (substTerm (liftSub (shiftSub r)) (appY (scanZ h) (.var 0))) = appY (scanZ h) (.var 0) := by
    unfold appY
    change Term.app (scanZ h) _ = Term.app (scanZ h) _
    congr; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  simpa only [List.map_nil,subst,instanceOf,z_scanBoolean,embedOpen,subst_const_zero,subst_const_one,hterm,boolForm] using he

theorem actual_less_scan_boolean : Derives [] (.all (embedOpen (z_scanBoolean lessStep))) :=
  z_paid_scan_boolean lessStep less_step_boolean

theorem less_scan_value_boolean : Derives [] (boolForm (appY lessScan (.var 0))) :=
  z_scan_all_elim lessStep actual_less_scan_boolean

theorem lessCode_boolean : Derives [] (boolForm (.app lessCode (vars 2))) := by
  unfold lessCode
  let t : Term 2 := ternary lessScan (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1)
  let s : Sub 3 2 := Fin.cases (succT (addT (.var 0) (.var 1))) (Fin.cases (.var 0) (fun _=>.var 1))
  have hs := Derives.sub s less_scan_value_boolean
  have ht : Derives [] (boolForm t) := by
    have he : substTerm s (appY lessScan (.var 0)) = t := by
      unfold appY t ternary
      change Term.app lessScan _ = Term.app lessScan _
      congr; funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> rfl
    simpa only [List.map_nil,subst_bool,he] using hs
  exact bool_replace _ _ (eq_symm_object (Derives.ax (Ax.term t))) ht

theorem less_boolean_at {n : Nat} (a b : Term n) : Derives [] (boolForm (lessT a b)) := by
  have hs := Derives.sub (Fin.cases a (fun _=>b)) lessCode_boolean
  simpa only [List.map_nil,subst_bool,subst_app_vars] using hs

-- Actual original goalStep composed product: prior × (index-bound ×
-- expected row equality). Both exact factors now have genuine Boolean proofs.
theorem goal_factor1_boolean : Derives [] (boolForm goalFactors.1) := less_boolean_at _ _
theorem goal_factor2_boolean : Derives [] (boolForm goalFactors.2) := eq_boolean_at _ _

theorem goal_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app goalStep (vars 6)))) := by
  apply Derives.impI
  rw [exact_goal_step]
  let t := mulT (.var 0 : Term 6) (mulT goalFactors.1 goalFactors.2)
  have hc : Derives [boolForm (.var 0)] (.eq (.app (.compose t) (vars 6)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) :=
    bool_mul_obj _ _ (Derives.hyp (by simp))
      (bool_mul_obj _ _ (Derives.weak (by simp) goal_factor1_boolean) (Derives.weak (by simp) goal_factor2_boolean))
  exact bool_replace _ _ (eq_symm_object hc) hb

theorem actual_goal_scan_boolean : Derives [] (.all (embedOpen (scanBoolean goalStep))) :=
  paid_scan_boolean goalStep goal_step_boolean

theorem goal_scan_value_boolean : Derives [] (boolForm (appY goalScan (.var 0))) :=
  scan_all_elim goalStep actual_goal_scan_boolean

theorem goal_even_complete : Derives [] (.imp (.not (.eq (.var 0) z))
    (.eq (appY goalScan (mul two (.var 0))) (appStep goalStep (appY goalScan (.var 0)) (.var 0)))) :=
  exact_even_rec goalStep goal_step_boolean

theorem goal_odd_complete : Derives [] (.eq (appY goalScan (succ (mul two (.var 0))))
      (appStep goalStep (appY goalScan (.var 0)) (.var 0))) :=
  exact_odd_rec goalStep goal_step_boolean

-- Exact original goal-row local factors at the parent, as actual formed terms.
def goalPrior : Term 5 := appY goalScan (.var 0)
def goalArgs : Sub 6 5 := Fin.cases goalPrior (Fin.cases (.var 0) (xVars 4))
def goalLocal1 : Term 5 := substTerm goalArgs goalFactors.1
def goalLocal2 : Term 5 := substTerm goalArgs goalFactors.2

theorem goal_local1_bool : Derives [] (boolForm goalLocal1) := by
  have hs := Derives.sub goalArgs goal_factor1_boolean
  simpa only [List.map_nil,subst_bool,goalLocal1] using hs

theorem goal_local2_bool : Derives [] (boolForm goalLocal2) := by
  have hs := Derives.sub goalArgs goal_factor2_boolean
  simpa only [List.map_nil,subst_bool,goalLocal2] using hs

theorem goal_step_matrix : Derives [] (.eq
    (appStep goalStep goalPrior (.var 0)) (mulT goalPrior (mulT goalLocal1 goalLocal2))) := by
  rw [exact_goal_step]
  let t := mulT (.var 0 : Term 6) (mulT goalFactors.1 goalFactors.2)
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub goalArgs ha
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,appStep,goalArgs,t,mulT,subst_binary,substTerm,goalLocal1,goalLocal2] using hs

theorem goal_step_one_descent {Γ : List (Form 5)}
    (hs : Derives Γ (.eq (appStep goalStep goalPrior (.var 0)) C1)) :
    Derives Γ (.and (.eq goalPrior C1) (.and (.eq goalLocal1 C1) (.eq goalLocal2 C1))) := by
  have hm : Derives Γ (.eq (mulT goalPrior (mulT goalLocal1 goalLocal2)) C1) :=
    eq_trans_obj (eq_symm_object (Derives.weak (by simp) goal_step_matrix)) hs
  have hp : Derives Γ (boolForm goalPrior) := Derives.weak (by simp) goal_scan_value_boolean
  have h1 : Derives Γ (boolForm goalLocal1) := Derives.weak (by simp) goal_local1_bool
  have h2 : Derives Γ (boolForm goalLocal2) := Derives.weak (by simp) goal_local2_bool
  have ht := bool_product_one _ _ hp (bool_mul_obj _ _ h1 h2) hm
  exact Derives.andI (Derives.andL ht) (bool_product_one _ _ h1 h2 (Derives.andR ht))

theorem goal_odd_one_descent {Γ : List (Form 5)}
    (hs : Derives Γ (.eq (appY goalScan (succ (mul two (.var 0)))) C1)) :
    Derives Γ (.and (.eq goalPrior C1) (.and (.eq goalLocal1 C1) (.eq goalLocal2 C1))) :=
  goal_step_one_descent (eq_trans_obj (eq_symm_object (Derives.weak (by simp) goal_odd_complete)) hs)

theorem goal_even_one_descent {Γ : List (Form 5)}
    (hne : Derives Γ (.not (.eq (.var 0) z)))
    (hs : Derives Γ (.eq (appY goalScan (mul two (.var 0))) C1)) :
    Derives Γ (.and (.eq goalPrior C1) (.and (.eq goalLocal1 C1) (.eq goalLocal2 C1))) :=
  goal_step_one_descent (eq_trans_obj (eq_symm_object (Derives.impE (Derives.weak (by simp) goal_even_complete) hne)) hs)

-- Actual proofCode outer framing factors and real base/proof scan terms.
def pFrameBase : Term 6 := zeroT (mspT (.var 2) (mulT (lenT (.var 1)) (lenT (.var 3))))
def pFrameRows : Term 6 := zeroT (mspT (.var 4) (mulT C5 (mulT (lenT (.var 1)) (lenT (.var 0)))))
def pFrameWidth : Term 6 := negT (zeroT (.var 1))
def pBaseScan : Term 6 := quaternary baseScan (.var 3) (.var 1) (.var 2) (.var 5)
def pProofScan : Term 6 := .app proofScan Term.var

def pBody : Term 6 := mulT pFrameBase (mulT pFrameRows (mulT pFrameWidth (mulT pBaseScan pProofScan)))

theorem exact_proofCode : proofCode = .compose pBody := rfl

theorem proofCode_matrix : Derives [] (.eq (.app proofCode (vars 6)) pBody) := by
  rw [exact_proofCode]; exact Derives.ax (Ax.term pBody)

theorem pFrameBase_bool : Derives [] (boolForm pFrameBase) := zero_boolean _
theorem pFrameRows_bool : Derives [] (boolForm pFrameRows) := zero_boolean _
theorem pFrameWidth_bool : Derives [] (boolForm pFrameWidth) := bit_boolean _

theorem pBaseScan_bool : Derives [] (boolForm pBaseScan) := by
  let s : Sub 4 6 := Fin.cases (.var 3) (Fin.cases (.var 1) (Fin.cases (.var 2) (fun _=>.var 5)))
  have hs := Derives.sub s base_scan_value_boolean
  have ht : substTerm s (appY baseScan (.var 0)) = pBaseScan := by
    unfold appY pBaseScan quaternary
    change Term.app baseScan _ = Term.app baseScan _
    congr; funext j; cases j using Fin.cases <;> rfl
  simpa only [List.map_nil,subst_bool,ht] using hs

theorem pProofScan_bool : Derives [] (boolForm pProofScan) := by
  have he : pProofScan = appY proofScan (.var 0) := by
    unfold pProofScan appY; congr; funext j; cases j using Fin.cases <;> rfl
  rw [he]; exact proof_scan_value_boolean

-- Actual passing full proofCode implies every framing and both scan flags.
-- This discharges the initial outer acceptance decomposition in the original
-- G2036 packed receipt, not an altered proof representation.
theorem proofCode_passes_components {Γ : List (Form 6)}
    (h : Derives Γ (.eq (.app proofCode (vars 6)) C1)) :
    Derives Γ (.and (.eq pFrameBase C1) (.and (.eq pFrameRows C1) (.and (.eq pFrameWidth C1)
      (.and (.eq pBaseScan C1) (.eq pProofScan C1))))) := by
  have hm : Derives Γ (.eq pBody C1) := eq_trans_obj (eq_symm_object (Derives.weak (by simp) proofCode_matrix)) h
  have b0 : Derives Γ (boolForm pFrameBase) := Derives.weak (by simp) pFrameBase_bool
  have b1 : Derives Γ (boolForm pFrameRows) := Derives.weak (by simp) pFrameRows_bool
  have b2 : Derives Γ (boolForm pFrameWidth) := Derives.weak (by simp) pFrameWidth_bool
  have b3 : Derives Γ (boolForm pBaseScan) := Derives.weak (by simp) pBaseScan_bool
  have b4 : Derives Γ (boolForm pProofScan) := Derives.weak (by simp) pProofScan_bool
  have b34 := bool_mul_obj _ _ b3 b4
  have b234 := bool_mul_obj _ _ b2 b34
  have b1234 := bool_mul_obj _ _ b1 b234
  have h0 := bool_product_one _ _ b0 b1234 hm
  have h1 := bool_product_one _ _ b1 b234 (Derives.andR h0)
  have h2 := bool_product_one _ _ b2 b34 (Derives.andR h1)
  have h3 := bool_product_one _ _ b3 b4 (Derives.andR h2)
  exact Derives.andI (Derives.andL h0) (Derives.andI (Derives.andL h1) (Derives.andI (Derives.andL h2) h3))

-- Actual goalCode outer framing and real goal scan.
def gFrame : Term 5 := zeroT (mspT (.var 4) (mulT C2 (mulT (lenT (.var 1)) (lenT (.var 0)))))
def gWidth : Term 5 := negT (zeroT (.var 1))
def gScan : Term 5 := .app goalScan Term.var
def gBody : Term 5 := mulT gFrame (mulT gWidth gScan)

theorem exact_goalCode : goalCode = .compose gBody := rfl

theorem goalCode_matrix : Derives [] (.eq (.app goalCode (vars 5)) gBody) := by
  rw [exact_goalCode]; exact Derives.ax (Ax.term gBody)

theorem gScan_bool : Derives [] (boolForm gScan) := by
  have he : gScan = appY goalScan (.var 0) := by
    unfold gScan appY; congr; funext j; cases j using Fin.cases <;> rfl
  rw [he]; exact goal_scan_value_boolean

theorem goalCode_passes_components {Γ : List (Form 5)}
    (h : Derives Γ (.eq (.app goalCode (vars 5)) C1)) :
    Derives Γ (.and (.eq gFrame C1) (.and (.eq gWidth C1) (.eq gScan C1))) := by
  have hm : Derives Γ (.eq gBody C1) := eq_trans_obj (eq_symm_object (Derives.weak (by simp) goalCode_matrix)) h
  have b0 : Derives Γ (boolForm gFrame) := Derives.weak (by simp) (zero_boolean _)
  have b1 : Derives Γ (boolForm gWidth) := Derives.weak (by simp) (bit_boolean _)
  have b2 : Derives Γ (boolForm gScan) := Derives.weak (by simp) gScan_bool
  have h0 := bool_product_one _ _ b0 (bool_mul_obj _ _ b1 b2) hm
  exact Derives.andI (Derives.andL h0) (bool_product_one _ _ b1 b2 (Derives.andR h0))

-- Full actual halving descent, indexed at the actual msp parent rather than
-- only two separately named parity cases. Shared scan parameters unchanged.
def proofDesc : Form 6 := .and (.eq proofPrior C1) (.and (.eq proofLocal1 C1) (.eq proofLocal2 C1))
def goalDesc : Form 5 := .and (.eq goalPrior C1) (.and (.eq goalLocal1 C1) (.eq goalLocal2 C1))

theorem proof_even_rule : Derives [] (.imp (.not (.eq (.var 0) z))
    (.imp (.eq (appY proofScan (mul two (.var 0))) C1) proofDesc)) := by
  apply Derives.impI; apply Derives.impI
  exact proof_even_one_descent (Derives.hyp (by simp)) (Derives.hyp (by simp))
theorem proof_odd_rule : Derives [] (.imp (.eq (appY proofScan (succ (mul two (.var 0)))) C1) proofDesc) := by
  apply Derives.impI
  exact proof_odd_one_descent (Derives.hyp (by simp))
theorem goal_even_rule : Derives [] (.imp (.not (.eq (.var 0) z))
    (.imp (.eq (appY goalScan (mul two (.var 0))) C1) goalDesc)) := by
  apply Derives.impI; apply Derives.impI
  exact goal_even_one_descent (Derives.hyp (by simp)) (Derives.hyp (by simp))
theorem goal_odd_rule : Derives [] (.imp (.eq (appY goalScan (succ (mul two (.var 0)))) C1) goalDesc) := by
  apply Derives.impI
  exact goal_odd_one_descent (Derives.hyp (by simp))

-- Generic actual half-prefix elimination using the genuine binary parity
-- theorem, exact actual substitution, and both supplied object descent rules.
theorem half_rule {r : Nat} (f : Code (r+1)) (D : Form (r+1))
    (he : Derives [] (.imp (.not (.eq (.var 0) z))
      (.imp (.eq (appY f (mul two (.var 0))) C1) D)))
    (ho : Derives [] (.imp (.eq (appY f (succ (mul two (.var 0)))) C1) D)) :
    Derives [] (.imp (.and (.not (.eq (.var 0) z)) (.eq (appY f (.var 0)) C1))
      (subst (changeFirst (ms (.var 0) one)) D)) := by
  let y : Term (r+1) := .var 0
  let t := ms y one
  let even := mul two t
  let odd := succ even
  let Γ : List (Form (r+1)) := [.and (.not (.eq y z)) (.eq (appY f y) C1)]
  have hg : Derives Γ (.and (.not (.eq y z)) (.eq (appY f y) C1)) := Derives.hyp (by simp [Γ])
  have hyn := Derives.andL hg
  have hy1 := Derives.andR hg
  have hp : Derives [] (.or (.eq y even) (.eq y odd)) := by
    simpa only [msT_eq,mulT_eq] using parity_obj y
  have hes := Derives.sub (changeFirst t) he
  have hes' : Derives [] (.imp (.not (.eq t z)) (.imp (.eq (appY f even) C1) (subst (changeFirst t) D))) := by
    simpa only [List.map_nil,subst,subst_appY_first,subst_mul_hist,subst_two_hist,subst_zero_hist,subst_const_one,substTerm,changeFirst,even] using hes
  have hos := Derives.sub (changeFirst t) ho
  have hsucc (a : Term (r+1)) : substTerm (changeFirst t) (succ a) = succ (substTerm (changeFirst t) a) := rfl
  have hos' : Derives [] (.imp (.eq (appY f odd) C1) (subst (changeFirst t) D)) := by
    simpa only [List.map_nil,subst,subst_appY_first,subst_mul_hist,subst_two_hist,subst_const_one,hsucc,substTerm,changeFirst,odd,even] using hos
  apply Derives.impI
  apply Derives.orE (Derives.weak (by simp) hp)
  · let Δ := (.eq y even)::Γ
    have hy : Derives Δ (.eq y even) := Derives.hyp (by simp [Δ])
    have hn : Derives Δ (.not (.eq t z)) := by
      apply Derives.notI
      let E := (.eq t z)::Δ
      have ht : Derives E (.eq t z) := Derives.hyp (by simp [E])
      have h2 : Derives E (.eq (mulT C2 t) (mulT C2 C0)) := binary_congr_right .mul _ _ _ ht
      have h3 : Derives E (.eq even (mul two z)) := by simpa only [mulT_eq] using h2
      have h4 : Derives E (.eq (mul two z) z) := by
        simpa only [mulT_eq] using (Derives.weak (by simp) (mul_zero_obj (C2 : Term (r+1))) : Derives E (.eq (mulT C2 C0) C0))
      exact Derives.notE (wcons _ (wcons _ hyn)) (eq_trans_obj (wcons _ hy) (eq_trans_obj h3 h4))
    have hchild : Derives Δ (.eq (appY f even) C1) := eq_trans_obj (eq_symm_object (appY_congr f _ _ hy)) (wcons _ hy1)
    exact Derives.impE (Derives.impE (Derives.weak (by simp) hes') hn) hchild
  · let Δ := (.eq y odd)::Γ
    have hy : Derives Δ (.eq y odd) := Derives.hyp (by simp [Δ])
    have hchild : Derives Δ (.eq (appY f odd) C1) := eq_trans_obj (eq_symm_object (appY_congr f _ _ hy)) (wcons _ hy1)
    exact Derives.impE (Derives.weak (by simp) hos') hchild

theorem proof_half_one : Derives [] (.imp (.and (.not (.eq (.var 0) z)) (.eq (appY proofScan (.var 0)) C1))
    (subst (changeFirst (ms (.var 0) one)) proofDesc)) :=
  half_rule proofScan proofDesc proof_even_rule proof_odd_rule

theorem goal_half_one : Derives [] (.imp (.and (.not (.eq (.var 0) z)) (.eq (appY goalScan (.var 0)) C1))
    (subst (changeFirst (ms (.var 0) one)) goalDesc)) :=
  half_rule goalScan goalDesc goal_even_rule goal_odd_rule

-- Extract exactly the actual local expressions as function of the paid row
-- index. Prefix contributes ONLY its length; prior flag contributes nothing.
def proofFactorsAt {n : Nat} (i w base bc rows cap : Term n) : Term n × Term n :=
 let result := rowField w rows i C0
 let tag := rowField w rows i C1
 let x := rowField w rows i C2
 let y := rowField w rows i C3
 let pivot := rowField w rows i C4
 let u := rowField w rows x C0
 let v := rowField w rows y C0
 let input := mulT (ATG.G2036.eqT tag C0) (mulT (lessT x (lenT bc)) (ATG.G2036.eqT result (sliceT w base x)))
 let res := mulT (ATG.G2036.eqT tag C1) (mulT (mulT (lessT x i) (lessT y i))
                        (quaternary resCode u v result pivot))
 let weak := mulT (ATG.G2036.eqT tag C2) (mulT (lessT x i) (binary weakCode u result))
 (zeroT (mspT result cap),ATG.G2036.orT input (ATG.G2036.orT res weak))

def goalFactorsAt {n : Nat} (i w rows lc gs : Term n) : Term n × Term n :=
 let j := mulT C2 i
 let idx := sliceT w gs j
 let want := sliceT w gs (succT j)
 (lessT idx (lenT lc),ATG.G2036.eqT want (rowField w rows idx C0))

theorem proof_factors_idx : proofFactors = proofFactorsAt (lenT (.var 1)) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) := rfl
theorem goal_factors_idx : goalFactors = goalFactorsAt (lenT (.var 1)) (.var 2) (.var 3) (.var 4) (.var 5) := rfl

theorem subst_ternary {n m : Nat} (s : Sub n m) (f : Code 3) (a b c : Term n) :
    substTerm s (ternary f a b c) = ternary f (substTerm s a) (substTerm s b) (substTerm s c) := by
  unfold ternary
  change Term.app f _ = Term.app f _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem subst_quaternary {n m : Nat} (s : Sub n m) (f : Code 4) (a b c d : Term n) :
    substTerm s (quaternary f a b c d) = quaternary f (substTerm s a) (substTerm s b) (substTerm s c) (substTerm s d) := by
  unfold quaternary
  change Term.app f _ = Term.app f _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem subst_c3 {n m : Nat} (s : Sub n m) : substTerm s (C3 : Term n) = (C3 : Term m) := by
  change substTerm s (succT C2) = succT C2; rw [subst_succT,subst_c2]
theorem subst_c4 {n m : Nat} (s : Sub n m) : substTerm s (C4 : Term n) = (C4 : Term m) := by
  change substTerm s (succT C3) = succT C3; rw [subst_succT,subst_c3]
theorem subst_c5 {n m : Nat} (s : Sub n m) : substTerm s (C5 : Term n) = (C5 : Term m) := by
  change substTerm s (succT C4) = succT C4; rw [subst_succT,subst_c4]

theorem subst_lenT {n m : Nat} (s : Sub n m) (a : Term n) : substTerm s (lenT a) = lenT (substTerm s a) := subst_unary _ _ _

theorem proofAt_subst1 {n m : Nat} (s : Sub n m) (i w b bc rows cap : Term n) :
    substTerm s (proofFactorsAt i w b bc rows cap).1 = (proofFactorsAt
      (substTerm s i) (substTerm s w) (substTerm s b) (substTerm s bc) (substTerm s rows) (substTerm s cap)).1 := by
  simp only [proofFactorsAt,zeroT,rowField,sliceT,mulT,addT,lenT,mspT,
    subst_binary,subst_unary,subst_const_zero,subst_c5]

theorem proofAt_subst2 {n m : Nat} (s : Sub n m) (i w b bc rows cap : Term n) :
    substTerm s (proofFactorsAt i w b bc rows cap).2 = (proofFactorsAt
      (substTerm s i) (substTerm s w) (substTerm s b) (substTerm s bc) (substTerm s rows) (substTerm s cap)).2 := by
  simp only [proofFactorsAt,rowField,sliceT,mulT,addT,lenT,mspT,eqT,lessT,orT,xorT,
    subst_binary,subst_unary,subst_quaternary,subst_const_zero,subst_const_one,subst_c2,subst_c3,subst_c4,subst_c5]

theorem goalAt_subst1 {n m : Nat} (s : Sub n m) (i w rows lc gs : Term n) :
    substTerm s (goalFactorsAt i w rows lc gs).1 = (goalFactorsAt
      (substTerm s i) (substTerm s w) (substTerm s rows) (substTerm s lc) (substTerm s gs)).1 := by
  simp only [goalFactorsAt,lessT,rowField,sliceT,mulT,addT,lenT,mspT,subst_binary,subst_unary,subst_c2]

theorem goalAt_subst2 {n m : Nat} (s : Sub n m) (i w rows lc gs : Term n) :
    substTerm s (goalFactorsAt i w rows lc gs).2 = (goalFactorsAt
      (substTerm s i) (substTerm s w) (substTerm s rows) (substTerm s lc) (substTerm s gs)).2 := by
  simp only [goalFactorsAt,eqT,rowField,sliceT,succT,mulT,addT,lenT,mspT,subst_binary,subst_unary,subst_const_zero,subst_c2,subst_c5]

theorem proofAt_congr1 {n : Nat} {Γ : List (Form n)} (i j w b bc rows cap : Term n)
    (he : Derives Γ (.eq i j)) : Derives Γ (.eq (proofFactorsAt i w b bc rows cap).1 (proofFactorsAt j w b bc rows cap).1) := by
  let p : Form (n+1) := .eq (weaken (proofFactorsAt i w b bc rows cap).1) (proofFactorsAt (.var 0) (weaken w) (weaken b) (weaken bc) (weaken rows) (weaken cap)).1
  have hp (t : Term n) : instanceOf p t = .eq (proofFactorsAt i w b bc rows cap).1 (proofFactorsAt t w b bc rows cap).1 := by
    unfold p instanceOf subst
    rw [subst_weaken_term,proofAt_subst1]
    simp only [subst_weaken_term,substTerm,plug]
    rfl
  rw [←hp j]
  apply Derives.eqReplace p i j he
  rw [hp i]; exact Derives.eqRefl _

theorem proofAt_congr2 {n : Nat} {Γ : List (Form n)} (i j w b bc rows cap : Term n)
    (he : Derives Γ (.eq i j)) : Derives Γ (.eq (proofFactorsAt i w b bc rows cap).2 (proofFactorsAt j w b bc rows cap).2) := by
  let p : Form (n+1) := .eq (weaken (proofFactorsAt i w b bc rows cap).2) (proofFactorsAt (.var 0) (weaken w) (weaken b) (weaken bc) (weaken rows) (weaken cap)).2
  have hp (t : Term n) : instanceOf p t = .eq (proofFactorsAt i w b bc rows cap).2 (proofFactorsAt t w b bc rows cap).2 := by
    unfold p instanceOf subst
    rw [subst_weaken_term,proofAt_subst2]
    simp only [subst_weaken_term,substTerm,plug]
    rfl
  rw [←hp j]
  apply Derives.eqReplace p i j he
  rw [hp i]; exact Derives.eqRefl _

theorem goalAt_congr1 {n : Nat} {Γ : List (Form n)} (i j w rows lc gs : Term n)
    (he : Derives Γ (.eq i j)) : Derives Γ (.eq (goalFactorsAt i w rows lc gs).1 (goalFactorsAt j w rows lc gs).1) := by
  let p : Form (n+1) := .eq (weaken (goalFactorsAt i w rows lc gs).1) (goalFactorsAt (.var 0) (weaken w) (weaken rows) (weaken lc) (weaken gs)).1
  have hp (t : Term n) : instanceOf p t = .eq (goalFactorsAt i w rows lc gs).1 (goalFactorsAt t w rows lc gs).1 := by
    unfold p instanceOf subst
    rw [subst_weaken_term,goalAt_subst1]
    simp only [subst_weaken_term,substTerm,plug]
    rfl
  rw [←hp j]
  apply Derives.eqReplace p i j he
  rw [hp i]; exact Derives.eqRefl _

theorem goalAt_congr2 {n : Nat} {Γ : List (Form n)} (i j w rows lc gs : Term n)
    (he : Derives Γ (.eq i j)) : Derives Γ (.eq (goalFactorsAt i w rows lc gs).2 (goalFactorsAt j w rows lc gs).2) := by
  let p : Form (n+1) := .eq (weaken (goalFactorsAt i w rows lc gs).2) (goalFactorsAt (.var 0) (weaken w) (weaken rows) (weaken lc) (weaken gs)).2
  have hp (t : Term n) : instanceOf p t = .eq (goalFactorsAt i w rows lc gs).2 (goalFactorsAt t w rows lc gs).2 := by
    unfold p instanceOf subst
    rw [subst_weaken_term,goalAt_subst2]
    simp only [subst_weaken_term,substTerm,plug]
    rfl
  rw [←hp j]
  apply Derives.eqReplace p i j he
  rw [hp i]; exact Derives.eqRefl _

-- Exact actual query-prefix and parent-index relation. The proof invariant
-- uses a literal queryPrefix word; the factor syntax depends only on length.
-- These four congruences are genuine object proofs for arbitrary actual
-- parent/query length equality, not semantic equality of evaluated masks.
theorem proof_QueryLen {n : Nat} {Γ : List (Form n)} (u v w b bc rows cap : Term n)
    (he : Derives Γ (.eq (lenT u) (lenT v)))
    (h1 : Derives Γ (.eq (proofFactorsAt (lenT u) w b bc rows cap).1 C1))
    (h2 : Derives Γ (.eq (proofFactorsAt (lenT u) w b bc rows cap).2 C1)) :
    Derives Γ (.and (.eq (proofFactorsAt (lenT v) w b bc rows cap).1 C1)
                  (.eq (proofFactorsAt (lenT v) w b bc rows cap).2 C1)) :=
  Derives.andI (eq_trans_obj (eq_symm_object (proofAt_congr1 _ _ _ _ _ _ _ he)) h1)
               (eq_trans_obj (eq_symm_object (proofAt_congr2 _ _ _ _ _ _ _ he)) h2)

theorem goal_QueryLen {n : Nat} {Γ : List (Form n)} (u v w rows lc gs : Term n)
    (he : Derives Γ (.eq (lenT u) (lenT v)))
    (h1 : Derives Γ (.eq (goalFactorsAt (lenT u) w rows lc gs).1 C1))
    (h2 : Derives Γ (.eq (goalFactorsAt (lenT u) w rows lc gs).2 C1)) :
    Derives Γ (.and (.eq (goalFactorsAt (lenT v) w rows lc gs).1 C1)
                  (.eq (goalFactorsAt (lenT v) w rows lc gs).2 C1)) :=
  Derives.andI (eq_trans_obj (eq_symm_object (goalAt_congr1 _ _ _ _ _ _ he)) h1)
               (eq_trans_obj (eq_symm_object (goalAt_congr2 _ _ _ _ _ _ he)) h2)

-- Historical length-halving equation from actual primitive base axiom.
theorem len_zero_obj {n : Nat} : Derives [] (.eq (lenT (C0:Term n)) C0) := by
  have h : Derives [] (embedOpen (.eq (len z : Term 2) z)) := Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (lenT (C0:Term 2)) C0) := h
  have hs := Derives.sub (fun _=>(C0:Term n)) hh
  simpa only [List.map_nil,subst,subst_lenT,subst_const_zero] using hs

theorem len_half_obj {n : Nat} (a : Term n) : Derives [] (.imp (.not (.eq a C0))
    (.eq (lenT a) (succT (lenT (mspT a C1))))) := by
  have h : Derives [] (embedOpen (.imp (.not (.eq x z)) (.eq (len x) (succ (len (ms x one)))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.imp (.not (.eq x C0)) (.eq (lenT x) (succT (lenT (mspT x C1))))) := by
    rw [msT_eq]; exact h
  have hs := Derives.sub (fun _=>a) hh
  simpa only [List.map_nil,subst,subst_succT,subst_lenT,mspT,subst_binary,subst_const_zero,subst_const_one,substTerm,x] using hs

-- These are the two specific ordinary comparator correctness obligations
-- still missing, not a global order-transitivity assumption.
def lessZero : Form 1 := .eq (lessT (.var 0) C0) C0
def lessSucc : Form 2 := .imp (.eq (lessT (.var 0) (succT (.var 1))) C1)
    (.or (.eq (lessT (.var 0) (.var 1)) C1) (.eq (.var 0) (.var 1)))

theorem less_zero_index {n : Nat} {Γ : List (Form n)} (h0 : Derives [] lessZero) (q : Term n)
    (hbad : Derives Γ (.eq (lessT (lenT q) (lenT C0)) C1)) : Derives Γ .falsum := by
  have hs := Derives.sub (fun _=>lenT q) h0
  have hz : Derives [] (.eq (lessT (lenT q) C0) C0) := by
    simpa only [List.map_nil,lessZero,subst,lessT,subst_binary,subst_const_zero,substTerm] using hs
  have he := binary_congr_right lessCode (lenT q) (lenT C0) C0 (Derives.weak (by simp) len_zero_obj : Derives Γ (.eq (lenT C0) C0))
  have hc := eq_trans_obj he (Derives.weak (by simp) hz)
  have h01 : Derives [] (.not (.eq (C0:Term n) C1)) := by
    have h := Derives.sub (Fin.elim0 : Sub 0 n) zero_ne_one_object
    simpa only [List.map_nil,subst,subst_const_one,subst_const_zero] using h
  exact Derives.notE (Derives.weak (by simp) h01) (eq_trans_obj (eq_symm_object hc) hbad)

theorem index_split {n : Nat} {Γ : List (Form n)} (hsucc : Derives [] lessSucc) (q y : Term n)
    (hne : Derives Γ (.not (.eq y C0)))
    (hin : Derives Γ (.eq (lessT (lenT q) (lenT y)) C1)) :
    Derives Γ (.or (.eq (lessT (lenT q) (lenT (mspT y C1))) C1)
      (.eq (lenT q) (lenT (mspT y C1)))) := by
  let a := lenT q
  let b := lenT (mspT y C1)
  have hl : Derives Γ (.eq (lenT y) (succT b)) := Derives.impE (Derives.weak (by simp) (len_half_obj y)) hne
  have he := binary_congr_right lessCode a (lenT y) (succT b) hl
  have hi : Derives Γ (.eq (lessT a (succT b)) C1) := eq_trans_obj (eq_symm_object he) hin
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have hs := Derives.sub s hsucc
  have hh : Derives [] (.imp (.eq (lessT a (succT b)) C1)
    (.or (.eq (lessT a b) C1) (.eq a b))) := by
    simpa only [List.map_nil,lessSucc,subst,lessT,subst_binary,subst_succT,subst_const_one,substTerm,h0,h1] using hs
  exact Derives.impE (Derives.weak (by simp) hh) hi

#print axioms len_zero_obj
#print axioms len_half_obj
#print axioms less_zero_index
#print axioms index_split
#print axioms proofAt_congr1
#print axioms proofAt_congr2
#print axioms goalAt_congr1
#print axioms goalAt_congr2
#print axioms proof_QueryLen
#print axioms goal_QueryLen
#print axioms proof_factors_idx
#print axioms goal_factors_idx
#print axioms proofAt_subst1
#print axioms proofAt_subst2
#print axioms goalAt_subst1
#print axioms goalAt_subst2
#print axioms proof_even_rule
#print axioms proof_odd_rule
#print axioms goal_even_rule
#print axioms goal_odd_rule
#print axioms half_rule
#print axioms proof_half_one
#print axioms goal_half_one
#print axioms goal_local1_bool
#print axioms goal_local2_bool
#print axioms goal_step_matrix
#print axioms goal_step_one_descent
#print axioms goal_odd_one_descent
#print axioms goal_even_one_descent
#print axioms exact_proofCode
#print axioms proofCode_matrix
#print axioms pFrameBase_bool
#print axioms pFrameRows_bool
#print axioms pFrameWidth_bool
#print axioms pBaseScan_bool
#print axioms pProofScan_bool
#print axioms proofCode_passes_components
#print axioms exact_goalCode
#print axioms goalCode_matrix
#print axioms gScan_bool
#print axioms goalCode_passes_components
#print axioms scanZ_zero_rec
#print axioms z_step_boolean_at
#print axioms z_bool_even
#print axioms z_bool_odd
#print axioms z_sub_even
#print axioms z_sub_odd
#print axioms z_bool_halving
#print axioms z_scan_pind_base
#print axioms z_scan_pind_step
#print axioms z_paid_scan_boolean
#print axioms z_scan_all_elim
#print axioms actual_less_scan_boolean
#print axioms less_scan_value_boolean
#print axioms lessCode_boolean
#print axioms less_boolean_at
#print axioms goal_factor1_boolean
#print axioms goal_factor2_boolean
#print axioms goal_step_boolean
#print axioms actual_goal_scan_boolean
#print axioms goal_scan_value_boolean
#print axioms goal_even_complete
#print axioms goal_odd_complete
#print axioms add_succ_obj
#print axioms add_02_obj
#print axioms mul_21_obj
#print axioms bit_one_ground
#print axioms bit_two_ground
#print axioms neg_ground
#print axioms neg_congr
#print axioms zero_add_bit
#print axioms choose_ground
#print axioms choose_congr
#print axioms choose_bool_branch
#print axioms choose_bool_obj
#print axioms less_step_boolean
end
end D2066
