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
