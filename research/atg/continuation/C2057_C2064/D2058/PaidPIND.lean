import BooleanObject
namespace D2058
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050
noncomputable section

-- General actual application congruence for the first argument; all other
-- physical receipt parameters remain exactly unchanged.
theorem appY_congr {r : Nat} {Γ : List (Form (r+1))} (f : Code (r+1)) (a b : Term (r+1))
    (he : Derives Γ (.eq a b)) : Derives Γ (.eq (appY f a) (appY f b)) := by
  let p : Form (r+2) := .eq (weaken (appY f a)) (.app f (Fin.cases (.var 0) (fun j=>weaken (xVars r j))))
  have hr (t : Term (r+1)) : instanceOf p t = .eq (appY f a) (appY f t) := by
    unfold p instanceOf subst; rw [subst_weaken_term]
    congr 1
    unfold appY
    change Term.app f _ = Term.app f _
    congr; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact subst_weaken_term t (xVars r j)
  rw [←hr b]
  apply Derives.eqReplace p a b he
  rw [hr a]; exact Derives.eqRefl _

-- Arbitrary substitution that changes only first argument, keeping the
-- receipt width/base/count/rows/cap parameters fixed.
def changeFirst {r : Nat} (t : Term (r+1)) : Sub (r+1) (r+1) := Fin.cases t (xVars r)

theorem subst_appY_first {r : Nat} (t a : Term (r+1)) (f : Code (r+1)) :
    substTerm (changeFirst t) (appY f a) = appY f (substTerm (changeFirst t) a) := by
  unfold appY
  change Term.app f _ = Term.app f _
  congr; funext j
  cases j using Fin.cases <;> rfl

theorem subst_appBase_first {r : Nat} (t : Term (r+1)) (g : Code r) :
    substTerm (changeFirst t) (appBase g) = appBase g := by rfl

theorem subst_appStep_first {r : Nat} (t a b : Term (r+1)) (h : Code (r+2)) :
    substTerm (changeFirst t) (appStep h a b) =
      appStep h (substTerm (changeFirst t) a) (substTerm (changeFirst t) b) := by
  unfold appStep
  change Term.app h _ = Term.app h _
  congr; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

-- Lift any actual proof under new hypothesis, no semantic validity rule.
theorem wcons {n : Nat} {Γ : List (Form n)} (q : Form n) {p : Form n}
    (h : Derives Γ p) : Derives (q::Γ) p := Derives.weak (by intro p hp; simp [hp]) h

theorem subst_bool {n m : Nat} (s : Sub n m) (a : Term n) :
    subst s (boolForm a) = boolForm (substTerm s a) := by
  simp only [boolForm,subst,subst_const_zero,subst_const_one]

-- From a genuine step-preservation proof, instantiate at previous scan and
-- actual prefix; exact output Boolean follows in same hypothesis context.
theorem step_boolean_at {r : Nat} (h : Code (r+2))
    (stepBool : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanC h) (.var 0)))
      (boolForm (appStep h (appY (scanC h) (.var 0)) (.var 0)))) := by
  let s : Sub (r+2) (r+1) := Fin.cases (appY (scanC h) (.var 0)) (Fin.cases (.var 0) (xVars r))
  have hs := Derives.sub s stepBool
  simpa only [List.map_nil,subst,subst_bool,subst_app_vars,substTerm,s,appStep] using hs

-- No order-transitivity or generic <=1 multiplication lemma. This actual
-- digit recurrence uses the precise Boolean prior assumption.
theorem bool_even {r : Nat} (h : Code (r+2))
    (stepBool : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanC h) (.var 0)))
      (.imp (.not (.eq (.var 0) z)) (boolForm (appY (scanC h) (mul two (.var 0)))))) := by
  let f := scanC h
  let y : Term (r+1) := .var 0
  let prev := appY f y
  let next := appStep h prev y
  let b : Code (r+1) := .compose C1
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form (r+1)) := [.not (.eq y z),boolForm prev]
  have hp : Derives Γ (boolForm prev) := Derives.hyp (by simp [Γ])
  have hn : Derives Γ (.not (.eq y z)) := Derives.hyp (by simp [Γ])
  have hs : Derives Γ (boolForm next) := Derives.impE (Derives.weak (by simp) (step_boolean_at h stepBool)) hp
  have hg : Derives Γ (.le next (appY b (mul two y))) :=
    replace_le_right (eq_symm_object (Derives.weak (by simp) (one_bound_term _))) (bool_to_bound _ hs)
  have ax : Derives [] (embedOpen (.imp
      (.and (.not (.eq y z)) (.le next (appY b (mul two y))))
      (.eq (appY f (mul two y)) next))) := by
    apply Derives.ax
    exact Ax.notation (.compose C1) h h b _ (by simp [notationAxioms,scanC,f,b,yVar,y,next,prev])
  have he : Derives Γ (.eq (appY f (mul two y)) next) :=
    Derives.impE (Derives.weak (by simp) ax) (Derives.andI hn hg)
  exact bool_replace _ _ (eq_symm_object he) hs

theorem bool_odd {r : Nat} (h : Code (r+2))
    (stepBool : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanC h) (.var 0)))
      (boolForm (appY (scanC h) (succ (mul two (.var 0)))))) := by
  let f := scanC h
  let y : Term (r+1) := .var 0
  let prev := appY f y
  let next := appStep h prev y
  let b : Code (r+1) := .compose C1
  apply Derives.impI
  let Γ : List (Form (r+1)) := [boolForm prev]
  have hp : Derives Γ (boolForm prev) := Derives.hyp (by simp [Γ])
  have hs : Derives Γ (boolForm next) := Derives.impE (Derives.weak (by simp) (step_boolean_at h stepBool)) hp
  have hg : Derives Γ (.le next (appY b (succ (mul two y)))) :=
    replace_le_right (eq_symm_object (Derives.weak (by simp) (one_bound_term _))) (bool_to_bound _ hs)
  have ax : Derives [] (embedOpen (.imp
      (.le next (appY b (succ (mul two y))))
      (.eq (appY f (succ (mul two y))) next))) := by
    apply Derives.ax
    exact Ax.notation (.compose C1) h h b _ (by simp [notationAxioms,scanC,f,b,yVar,y,next,prev])
  have he : Derives Γ (.eq (appY f (succ (mul two y))) next) :=
    Derives.impE (Derives.weak (by simp) ax) hg
  exact bool_replace _ _ (eq_symm_object he) hs

theorem subst_mul_hist {n m : Nat} (s : Sub n m) (a b : Term n) :
    substTerm s (mul a b) = mul (substTerm s a) (substTerm s b) := by
  rw [←mulT_eq,←mulT_eq]
  exact subst_binary _ _ _ _

theorem subst_two_hist {n m : Nat} (s : Sub n m) : substTerm s (two : Term n) = (two : Term m) := by
  change substTerm s (succT C1) = succT C1
  rw [subst_succT,subst_const_one]

theorem subst_zero_hist {n m : Nat} (s : Sub n m) : substTerm s (z : Term n) = (z : Term m) := subst_const_zero s

theorem sub_even {r : Nat} (h : Code (r+2)) (t : Term (r+1))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanC h) t))
      (.imp (.not (.eq t z)) (boolForm (appY (scanC h) (mul two t))))) := by
  have hs := Derives.sub (changeFirst t) (bool_even h hb)
  simpa only [List.map_nil,subst,subst_bool,subst_appY_first,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,changeFirst] using hs

theorem sub_odd {r : Nat} (h : Code (r+2)) (t : Term (r+1))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanC h) t))
      (boolForm (appY (scanC h) (succ (mul two t))))) := by
  have hs := Derives.sub (changeFirst t) (bool_odd h hb)
  have hsuc (a : Term (r+1)) : substTerm (changeFirst t) (succ a) = succ (substTerm (changeFirst t) a) := rfl
  simpa only [List.map_nil,subst,subst_bool,subst_appY_first,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,changeFirst] using hs

-- Actual halving step: binary parity clause yields even or odd, including
-- even zero-parent branch. Every local proof is derived using object logic.
theorem bool_halving {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (boolForm (appY (scanC h) (ms (.var 0) one)))
      (boolForm (appY (scanC h) (.var 0)))) := by
  let f := scanC h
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
      have hf0 : Derives E (.eq (appY f z) C1) := Derives.weak (by simp) (scan_zero_rec h)
      exact Derives.orR (eq_trans_obj (appY_congr f _ _ hzero) hf0)
    · let E := (.not (.eq t z))::Δ
      have ht : Derives E (.not (.eq t z)) := Derives.hyp (by simp [E])
      have hy : Derives E (.eq y even) := wcons _ he
      have hbp : Derives E (boolForm (appY f t)) := wcons _ (wcons _ hp)
      have hs : Derives E (boolForm (appY f even)) :=
        Derives.impE (Derives.impE (Derives.weak (by simp) (sub_even h t hb)) hbp) ht
      exact bool_replace _ _ (eq_symm_object (appY_congr f _ _ hy)) hs
  · let Δ := (.eq y odd)::Γ
    have hy : Derives Δ (.eq y odd) := Derives.hyp (by simp [Δ])
    have hbp : Derives Δ (boolForm (appY f t)) := wcons _ hp
    have hs : Derives Δ (boolForm (appY f odd)) := Derives.impE (Derives.weak (by simp) (sub_odd h t hb)) hbp
    exact bool_replace _ _ (eq_symm_object (appY_congr f _ _ hy)) hs

-- Actual open object formula for Boolean scan history, not a semantic lemma.
def scanBoolean {r : Nat} (h : Code (r+2)) : OpenFormula (r+1) :=
    .or (.eq (appY (scanC h) (.var 0)) C0) (.eq (appY (scanC h) (.var 0)) C1)

theorem scanBase_sub {r : Nat} (f : Code (r+1)) :
    substTerm (plug (z : Term r)) (appY f (.var 0)) = substTerm (plug (z : Term r)) (appY f z) := by
  unfold appY
  change Term.app f _ = Term.app f _
  congr; funext j
  cases j using Fin.cases with
  | zero => exact (subst_zero_hist _).symm
  | succ j => rfl

theorem scan_pind_base {r : Nat} (h : Code (r+2)) : Derives [] (pindBase (scanBoolean h)) := by
  have hz := Derives.sub (plug (z : Term r)) (scan_zero_rec h)
  apply Derives.orR
  simpa only [List.map_nil,subst,subst_const_one,pindBase,scanBoolean,embedOpen,instanceOf,scanBase_sub] using hz

theorem scan_pind_step {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.all (.imp (pindParent (scanBoolean h)) (embedOpen (scanBoolean h)))) := by
  apply Derives.allI
  have he : pindParent (scanBoolean h) = boolForm (appY (scanC h) (ms (.var 0) one)) := by
    unfold pindParent scanBoolean boolForm
    change subst (changeFirst (ms (.var 0) one)) _ = _
    simp only [embedOpen,subst,subst_appY_first,subst_const_zero,subst_const_one,substTerm,changeFirst]
    rfl
  rw [he]
  exact bool_halving h hb

theorem paid_scan_boolean {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.all (embedOpen (scanBoolean h))) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction (scanBoolean h))) (scan_pind_base h)) (scan_pind_step h hb)

-- Actual G2036 proof and base receipts: closed object proof, no proof parameter.
theorem actual_proof_scan_boolean : Derives [] (.all (embedOpen (scanBoolean proofStep))) :=
    paid_scan_boolean proofStep proof_step_boolean

theorem actual_base_scan_boolean : Derives [] (.all (embedOpen (scanBoolean baseStep))) :=
    paid_scan_boolean baseStep base_step_boolean

-- Remove the induction binder at an arbitrary actual free degree variable,
-- retaining the original receipt parameters by the historical substitutions.
theorem scan_all_elim {r : Nat} (h : Code (r+2))
    (hu : Derives [] (.all (embedOpen (scanBoolean h)))) :
    Derives [] (boolForm (appY (scanC h) (.var 0))) := by
  have hs := Derives.sub (shiftSub r) hu
  have he := Derives.allE (.var 0) hs
  have hterm : substTerm (plug (.var 0))
      (substTerm (liftSub (shiftSub r)) (appY (scanC h) (.var 0))) = appY (scanC h) (.var 0) := by
    unfold appY
    change Term.app (scanC h) _ = Term.app (scanC h) _
    congr; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  simpa only [List.map_nil,subst,instanceOf,scanBoolean,embedOpen,subst_const_zero,subst_const_one,hterm,boolForm] using he

theorem proof_scan_value_boolean : Derives [] (boolForm (appY proofScan (.var 0))) :=
  scan_all_elim proofStep actual_proof_scan_boolean

theorem base_scan_value_boolean : Derives [] (boolForm (appY baseScan (.var 0))) :=
  scan_all_elim baseStep actual_base_scan_boolean

-- Equality scan uses the exact G2036 eqBitT (outer bit0). No comparison
-- semantics or universal standard truth required, only Boolean membership.
theorem eq_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app eqStep (vars 4)))) := by
  apply Derives.impI
  unfold eqStep
  let t := mulT (.var 0 : Term 4) (eqBitT (bitT (.var 2) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1))))
  have hc : Derives [boolForm (.var 0)] (.eq (.app (.compose t) (vars 4)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) :=
    bool_mul_obj _ _ (Derives.hyp (by simp)) (Derives.weak (by simp) (bit_boolean _))
  exact bool_replace _ _ (eq_symm_object hc) hb

theorem actual_eq_scan_boolean : Derives [] (.all (embedOpen (scanBoolean eqStep))) :=
    paid_scan_boolean eqStep eq_step_boolean

theorem eq_scan_value_boolean : Derives [] (boolForm (appY eqScan (.var 0))) :=
    scan_all_elim eqStep actual_eq_scan_boolean

-- Actual formed equality code is a composition of the above Boolean scan.
theorem eqCode_boolean : Derives [] (boolForm (.app ATG.G2036.eqCode (vars 2))) := by
  unfold ATG.G2036.eqCode
  let t : Term 2 := ternary eqScan (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1)
  let s : Sub 3 2 := Fin.cases (succT (addT (.var 0) (.var 1))) (Fin.cases (.var 0) (fun _=>.var 1))
  have hs := Derives.sub s eq_scan_value_boolean
  have ht : Derives [] (boolForm t) := by
    have he : substTerm s (appY eqScan (.var 0)) = t := by
      unfold appY t ternary
      change Term.app eqScan _ = Term.app eqScan _
      congr; funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> rfl
    simpa only [List.map_nil,subst_bool,he] using hs
  exact bool_replace _ _ (eq_symm_object (Derives.ax (Ax.term t))) ht

theorem eq_boolean_at {n : Nat} (a b : Term n) : Derives [] (boolForm (ATG.G2036.eqT a b)) := by
  have hs := Derives.sub (Fin.cases a (fun _=>b)) eqCode_boolean
  simpa only [List.map_nil,subst_bool,subst_app_vars] using hs

-- Digit recurrences now really have their bound guard discharged by the
-- complete scan PIND, no generic orderTrans or mulClosure assumed.
theorem guard_from_pind {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.le (appStep h (appY (scanC h) (.var 0)) (.var 0)) C1) :=
  bool_to_bound _ (Derives.impE (step_boolean_at h hb) (scan_all_elim h (paid_scan_boolean h hb)))

theorem exact_even_rec {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY (scanC h) (mul two (.var 0))) (appStep h (appY (scanC h) (.var 0)) (.var 0)))) := by
  let f := scanC h
  let b : Code (r+1) := .compose C1
  have hg : Derives [] (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (mul two (.var 0)))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) (guard_from_pind h hb)
  have ha : Derives [] (embedOpen (.imp
    (.and (.not (.eq (.var 0) z)) (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (mul two (.var 0)))))
    (.eq (appY f (mul two (.var 0))) (appStep h (appY f (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C1) h h b _ (by simp [notationAxioms,scanC,f,b,yVar])
  apply Derives.impI
  exact Derives.impE (Derives.weak (by simp) ha) (Derives.andI (Derives.hyp (by simp [embedOpen])) (Derives.weak (by simp) hg))

theorem exact_odd_rec {r : Nat} (h : Code (r+2))
    (hb : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app h (vars (r+2)))))) :
    Derives [] (.eq (appY (scanC h) (succ (mul two (.var 0)))) (appStep h (appY (scanC h) (.var 0)) (.var 0))) := by
  let f := scanC h
  let b : Code (r+1) := .compose C1
  have hg : Derives [] (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0))))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) (guard_from_pind h hb)
  have ha : Derives [] (embedOpen (.imp
    (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0)))))
    (.eq (appY f (succ (mul two (.var 0)))) (appStep h (appY f (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C1) h h b _ (by simp [notationAxioms,scanC,f,b,yVar])
  exact Derives.impE ha hg

theorem proof_even_complete : Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY proofScan (mul two (.var 0))) (appStep proofStep (appY proofScan (.var 0)) (.var 0)))) :=
  exact_even_rec proofStep proof_step_boolean

theorem proof_odd_complete : Derives [] (.eq (appY proofScan (succ (mul two (.var 0))))
      (appStep proofStep (appY proofScan (.var 0)) (.var 0))) :=
  exact_odd_rec proofStep proof_step_boolean

theorem base_even_complete : Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY baseScan (mul two (.var 0))) (appStep baseStep (appY baseScan (.var 0)) (.var 0)))) :=
  exact_even_rec baseStep base_step_boolean

theorem base_odd_complete : Derives [] (.eq (appY baseScan (succ (mul two (.var 0))))
      (appStep baseStep (appY baseScan (.var 0)) (.var 0))) :=
  exact_odd_rec baseStep base_step_boolean

-- Exact Boolean product one cancellation, not merely <=1 or standard truth.
theorem bool_product_one {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (boolForm a)) (hb : Derives Γ (boolForm b))
    (hm : Derives Γ (.eq (mulT a b) C1)) : Derives Γ (.and (.eq a C1) (.eq b C1)) := by
  have h01 : Derives [] (.not (.eq (C0 : Term n) C1)) := by
    have hs := Derives.sub (Fin.elim0 : Sub 0 n) zero_ne_one_object
    simpa only [List.map_nil,subst,subst_const_zero,subst_const_one] using hs
  apply Derives.orE ha
  · apply Derives.orE (wcons _ hb)
    · let G := (.eq b C0)::(.eq a C0)::Γ
      have h0 : Derives G (.eq b C0) := Derives.hyp (by simp [G])
      have hh : Derives G (.eq (mulT a b) C0) := eq_trans_obj (binary_congr_right .mul a b C0 h0) (Derives.weak (by simp) (mul_zero_obj a))
      have bad : Derives G (.eq C0 C1) := eq_trans_obj (eq_symm_object hh) (wcons _ (wcons _ hm))
      exact Derives.falseE (Derives.notE (Derives.weak (by simp) h01) bad)
    · let G := (.eq b C1)::(.eq a C0)::Γ
      have h0 : Derives G (.eq a C0) := Derives.hyp (by simp [G])
      have h1 : Derives G (.eq b C1) := Derives.hyp (by simp [G])
      have hh : Derives G (.eq (mulT a b) C0) := eq_trans_obj (eq_trans_obj (binary_congr_left .mul a C0 b h0) (binary_congr_right .mul C0 b C1 h1))
        (Derives.weak (by simp) (ground_mul_bits false true))
      have bad : Derives G (.eq C0 C1) := eq_trans_obj (eq_symm_object hh) (wcons _ (wcons _ hm))
      exact Derives.falseE (Derives.notE (Derives.weak (by simp) h01) bad)
  · apply Derives.orE (wcons _ hb)
    · let G := (.eq b C0)::(.eq a C1)::Γ
      have h0 : Derives G (.eq b C0) := Derives.hyp (by simp [G])
      have hh : Derives G (.eq (mulT a b) C0) := eq_trans_obj (binary_congr_right .mul a b C0 h0) (Derives.weak (by simp) (mul_zero_obj a))
      have bad : Derives G (.eq C0 C1) := eq_trans_obj (eq_symm_object hh) (wcons _ (wcons _ hm))
      exact Derives.falseE (Derives.notE (Derives.weak (by simp) h01) bad)
    · exact Derives.andI (Derives.hyp (by simp)) (Derives.hyp (by simp))

-- Actual parent-local factors with original proofScan receipt parameters.
def proofPrior : Term 6 := appY proofScan (.var 0)
def proofArgs : Sub 7 6 := Fin.cases proofPrior (Fin.cases (.var 0) (xVars 5))
def proofLocal1 : Term 6 := substTerm proofArgs proofFactors.1
def proofLocal2 : Term 6 := substTerm proofArgs proofFactors.2

theorem proof_local1_bool : Derives [] (boolForm proofLocal1) := by
  have hs := Derives.sub proofArgs proof_factor1_boolean
  simpa only [List.map_nil,subst_bool,proofLocal1] using hs

theorem proof_local2_bool : Derives [] (boolForm proofLocal2) := by
  have hs := Derives.sub proofArgs proof_factor2_boolean
  simpa only [List.map_nil,subst_bool,proofLocal2] using hs

theorem proof_step_matrix : Derives [] (.eq
    (appStep proofStep proofPrior (.var 0)) (mulT proofPrior (mulT proofLocal1 proofLocal2))) := by
  rw [exact_proof_step]
  let t := mulT (.var 0 : Term 7) (mulT proofFactors.1 proofFactors.2)
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub proofArgs ha
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,appStep,proofArgs,t,mulT,subst_binary,substTerm,proofLocal1,proofLocal2] using hs

-- Sound actual single paid-prefix descent. Both prior and exact local checks
-- are forced one by an accepted step. No external arithmetic axiom.
theorem proof_step_one_descent {Γ : List (Form 6)}
    (hs : Derives Γ (.eq (appStep proofStep proofPrior (.var 0)) C1)) :
    Derives Γ (.and (.eq proofPrior C1) (.and (.eq proofLocal1 C1) (.eq proofLocal2 C1))) := by
  have hm : Derives Γ (.eq (mulT proofPrior (mulT proofLocal1 proofLocal2)) C1) :=
    eq_trans_obj (eq_symm_object (Derives.weak (by simp) proof_step_matrix)) hs
  have hp : Derives Γ (boolForm proofPrior) := Derives.weak (by simp) proof_scan_value_boolean
  have h1 : Derives Γ (boolForm proofLocal1) := Derives.weak (by simp) proof_local1_bool
  have h2 : Derives Γ (boolForm proofLocal2) := Derives.weak (by simp) proof_local2_bool
  have ht := bool_product_one _ _ hp (bool_mul_obj _ _ h1 h2) hm
  exact Derives.andI (Derives.andL ht) (bool_product_one _ _ h1 h2 (Derives.andR ht))

theorem proof_odd_one_descent {Γ : List (Form 6)}
    (hs : Derives Γ (.eq (appY proofScan (succ (mul two (.var 0)))) C1)) :
    Derives Γ (.and (.eq proofPrior C1) (.and (.eq proofLocal1 C1) (.eq proofLocal2 C1))) :=
  proof_step_one_descent (eq_trans_obj (eq_symm_object (Derives.weak (by simp) proof_odd_complete)) hs)

theorem proof_even_one_descent {Γ : List (Form 6)}
    (hne : Derives Γ (.not (.eq (.var 0) z)))
    (hs : Derives Γ (.eq (appY proofScan (mul two (.var 0))) C1)) :
    Derives Γ (.and (.eq proofPrior C1) (.and (.eq proofLocal1 C1) (.eq proofLocal2 C1))) :=
  proof_step_one_descent (eq_trans_obj (eq_symm_object (Derives.impE (Derives.weak (by simp) proof_even_complete) hne)) hs)

#print axioms proof_local1_bool
#print axioms proof_local2_bool
#print axioms proof_step_matrix
#print axioms proof_step_one_descent
#print axioms proof_odd_one_descent
#print axioms proof_even_one_descent
#print axioms guard_from_pind
#print axioms exact_even_rec
#print axioms exact_odd_rec
#print axioms proof_even_complete
#print axioms proof_odd_complete
#print axioms base_even_complete
#print axioms base_odd_complete
#print axioms bool_product_one
#print axioms scan_all_elim
#print axioms proof_scan_value_boolean
#print axioms base_scan_value_boolean
#print axioms eq_step_boolean
#print axioms actual_eq_scan_boolean
#print axioms eq_scan_value_boolean
#print axioms eqCode_boolean
#print axioms eq_boolean_at
#print axioms sub_even
#print axioms sub_odd
#print axioms bool_halving
#print axioms scan_pind_base
#print axioms scan_pind_step
#print axioms paid_scan_boolean
#print axioms actual_proof_scan_boolean
#print axioms actual_base_scan_boolean
#print axioms appY_congr
#print axioms subst_appY_first
#print axioms subst_appStep_first
#print axioms step_boolean_at
#print axioms bool_even
#print axioms bool_odd
end
end D2058
