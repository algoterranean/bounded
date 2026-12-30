namespace D2154
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122
noncomputable section
set_option maxHeartbeats 6000000

-- Formed actual min using the already object-verified G2036 comparator and
-- selector. The earlier D2034 historical leLoop comparator has not yet been
-- proved equivalent in the object source; this is a distinct formed Code
-- with the same standard recurrence, not an alteration of historical Q.
def capT {n : Nat} (B v : Term n) : Term n := chooseT (lessT B v) B v

theorem strict_of_notle {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.not (.le b a))) : Derives Γ (strictF a b) := by
  apply Derives.orE (weak0 (total_source a b))
  · have hl : Derives (.le a b::Γ) (.le a b) := Derives.hyp (by simp)
    apply Derives.andI hl
    apply Derives.notI
    have he : Derives (.eq a b::.le a b::Γ) (.eq a b) := Derives.hyp (by simp)
    exact Derives.notE (wcons _ (wcons _ h)) (replace_le_left he (weak0 (refl_source a)))
  · exact Derives.falseE (Derives.notE (wcons _ h) (Derives.hyp (by simp)))

theorem less_zero_of_reverse {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.le b a)) : Derives Γ (.eq (lessT a b) C0) := by
  apply Derives.orE (weak0 (less_boolean_at a b))
  · exact Derives.hyp (by simp)
  · have hf : Derives (.eq (lessT a b) C1::Γ) (.eq (lessT a b) C1) := Derives.hyp (by simp)
    have hs := Derives.impE (Derives.andL (weak0 (lessCorrect_source a b))) hf
    have he := Derives.impE (weak0 (anti_source a b)) (Derives.andI (Derives.andL hs) (wcons _ h))
    exact Derives.falseE (Derives.notE (Derives.andR hs) he)

theorem cap_small {n : Nat} (B v : Term n) :
    Derives [] (.imp (.le v B) (.eq (capT B v) v)) := by
  apply Derives.impI
  have h : Derives [.le v B] (.le v B) := Derives.hyp (by simp)
  exact choose_numeric_from false _ _ _ (less_zero_of_reverse B v h)

theorem cap_large {n : Nat} (B v : Term n) :
    Derives [] (.imp (.le B v) (.eq (capT B v) B)) := by
  apply Derives.impI
  let Γ : List (Form n) := [.le B v]
  have h : Derives Γ (.le B v) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq B v)))
  · have he : Derives (.eq B v::Γ) (.eq B v) := Derives.hyp (by simp)
    have hr := replace_le_right (eq_symm_object he) (weak0 (refl_source v))
    exact eq_trans_obj (Derives.impE (weak0 (cap_small B v)) hr) (eq_symm_object he)
  · have hn : Derives (.not (.eq B v)::Γ) (.not (.eq B v)) := Derives.hyp (by simp)
    have hf := Derives.impE (Derives.andR (weak0 (lessCorrect_source B v))) (Derives.andI (wcons _ h) hn)
    exact choose_numeric_from true _ _ _ hf

theorem cap_bound {n : Nat} (B v : Term n) :
    Derives [] (.and (.le (capT B v) B) (.le (capT B v) v)) := by
  apply Derives.orE (weak0 (total_source B v))
  · have h : Derives [.le B v] (.le B v) := Derives.hyp (by simp)
    have he := eq_symm_object (Derives.impE (weak0 (cap_large B v)) h)
    exact Derives.andI (replace_le_left he (weak0 (refl_source B))) (replace_le_left he h)
  · have h : Derives [.le v B] (.le v B) := Derives.hyp (by simp)
    have he := eq_symm_object (Derives.impE (weak0 (cap_small B v)) h)
    exact Derives.andI (replace_le_left he h) (replace_le_left he (weak0 (refl_source v)))

theorem cap_lower {n : Nat} {Γ : List (Form n)} (B v u : Term n)
    (hB : Derives Γ (.le u B)) (hv : Derives Γ (.le u v)) :
    Derives Γ (.le u (capT B v)) := by
  apply Derives.orE (weak0 (total_source B v))
  · have h : Derives (.le B v::Γ) (.le B v) := Derives.hyp (by simp)
    exact replace_le_right (eq_symm_object (Derives.impE (weak0 (cap_large B v)) h)) (wcons _ hB)
  · have h : Derives (.le v B::Γ) (.le v B) := Derives.hyp (by simp)
    exact replace_le_right (eq_symm_object (Derives.impE (weak0 (cap_small B v)) h)) (wcons _ hv)

theorem le_trans {n : Nat} {Γ : List (Form n)} (a b c : Term n)
    (h : Derives Γ (.le a b)) (g : Derives Γ (.le b c)) : Derives Γ (.le a c) :=
  trans_apply orderTrans_source a b c h g

theorem cap_mono {n : Nat} (B D x y : Term n) :
    Derives [] (.imp (.and (.le B D) (.le x y)) (.le (capT B x) (capT D y))) := by
  apply Derives.impI
  let Γ : List (Form n) := [.and (.le B D) (.le x y)]
  have h : Derives Γ (.and (.le B D) (.le x y)) := Derives.hyp (by simp [Γ])
  have hc : Derives Γ (.and (.le (capT B x) B) (.le (capT B x) x)) := weak0 (cap_bound B x)
  exact cap_lower D y _ (le_trans _ _ _ (Derives.andL hc) (Derives.andL h))
    (le_trans _ _ _ (Derives.andR hc) (Derives.andR h))

theorem cap_nested {n : Nat} (C B x : Term n) :
    Derives [] (.imp (.le C B) (.eq (capT C (capT B x)) (capT C x))) := by
  apply Derives.impI
  let Γ : List (Form n) := [.le C B]
  have h : Derives Γ (.le C B) := Derives.hyp (by simp [Γ])
  have h1 : Derives Γ (.and (.le (capT C (capT B x)) C) (.le (capT C (capT B x)) (capT B x))) :=
    weak0 (cap_bound C (capT B x))
  have h2 : Derives Γ (.and (.le (capT B x) B) (.le (capT B x) x)) := weak0 (cap_bound B x)
  have h3 : Derives Γ (.and (.le (capT C x) C) (.le (capT C x) x)) := weak0 (cap_bound C x)
  have hl := cap_lower C x _ (Derives.andL h1) (le_trans _ _ _ (Derives.andR h1) (Derives.andR h2))
  have hr := cap_lower C (capT B x) _ (Derives.andL h3)
    (cap_lower B x _ (le_trans _ _ _ (Derives.andL h3) h) (Derives.andR h3))
  exact Derives.impE (weak0 (anti_source _ _)) (Derives.andI hl hr)

-- Recurrence is a real formed intrinsic Code. The step omits its paid-index
-- argument, just like D2034, and consumes one bit of the supplied carrier.
def cappedStep : Code 4 := .compose (capT (.var 3) (mulT (.var 2) (.var 0)))
def cappedB : Code 3 := .compose (.var 2)
def cappedG : Code 2 := .compose C1
def cappedCode : Code 3 := .notation cappedG cappedStep cappedStep cappedB
def cappedT {n : Nat} (q b B : Term n) : Term n := ternary cappedCode q b B

theorem capStep_exact {n : Nat} (r p b B : Term n) :
    Derives [] (.eq (quaternary cappedStep r p b B) (capT B (mulT b r))) := by
  let t : Term 4 := capT (.var 3) (mulT (.var 2) (.var 0))
  let s : Sub 4 n := Fin.cases r (Fin.cases p (Fin.cases b (fun _=>B)))
  have ht := Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have hform : Derives [] (.eq (.app (.compose t) s) (substTerm s t)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using ht
  have he : substTerm s t=capT B (mulT b r) := by
    unfold t capT chooseT lessT negT mulT addT
    simp only [subst_binary,subst_unary,subst_succT,substTerm]
    rfl
  rw [he] at hform; exact hform

theorem capBound_exact {n : Nat} (q b B : Term n) :
    Derives [] (.eq (ternary cappedB q b B) B) := by
  let t : Term 3 := .var 2
  have h := Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) (Derives.ax (Ax.term t) :
    Derives [] (embedOpen (termAxiom t)))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,t] using h

theorem capped_bound_canonical :
    Derives [] (.le (appY cappedCode (.var 0)) (appY cappedB (.var 0))) := by
  change Derives [] (embedOpen (.le (appY cappedCode (.var 0)) (appY cappedB (.var 0))))
  apply Derives.ax
  exact Ax.notation cappedG cappedStep cappedStep cappedB _ (by simp [notationAxioms,cappedCode,yVar])

theorem capped_bound {n : Nat} (q b B : Term n) : Derives [] (.le (cappedT q b B) B) := by
  have h := Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) capped_bound_canonical
  have h0 : (Fin.cases q (Fin.cases b (fun _=>B)) : Sub 3 n) 0=q := rfl
  have h' : Derives [] (.le (cappedT q b B) (ternary cappedB q b B)) := by
    simpa only [List.map_nil,subst,wit_args_Y,substTerm,h0,cappedT] using h
  exact replace_le_right (capBound_exact q b B) h'

theorem capBase_formula {n : Nat} (b B : Term n) :
    Derives [] (.eq (binary cappedG b B) C1) := by
  have h := Derives.sub (Fin.cases b (fun _=>B)) (Derives.ax (Ax.term (C1 : Term 2)) :
    Derives [] (embedOpen (termAxiom (C1 : Term 2))))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,subst_const_one] using h

theorem capped_zero {n : Nat} (b B : Term n) :
    Derives [] (.imp (.le C1 B) (.eq (cappedT C0 b B) C1)) := by
  have h : Derives [] (.imp (.le (appBase cappedG) (appY cappedB z))
      (.eq (appY cappedCode z) (appBase cappedG))) := by
    change Derives [] (embedOpen (.imp (.le (appBase cappedG) (appY cappedB z))
      (.eq (appY cappedCode z) (appBase cappedG))))
    apply Derives.ax
    exact Ax.notation cappedG cappedStep cappedStep cappedB _ (by simp [notationAxioms,cappedCode,yVar])
  have h' := Derives.sub (Fin.cases (C0:Term n) (Fin.cases b (fun _=>B))) h
  have he : Derives [] (.imp (.le (binary cappedG b B) (ternary cappedB C0 b B))
      (.eq (cappedT C0 b B) (binary cappedG b B))) := by
    have hs : substTerm (Fin.cases (C0:Term n) (Fin.cases b (fun _=>B))) (appBase cappedG) =
      binary cappedG b B := by
      unfold appBase binary
      change Term.app cappedG _ = Term.app cappedG _
      rfl
    simpa only [List.map_nil,subst,subst_zero_hist,wit_args_Y,hs,cappedT] using h'
  apply Derives.impI
  have hB : Derives [.le C1 B] (.le C1 B) := Derives.hyp (by simp)
  have hg := replace_le_right (eq_symm_object (weak0 (capBound_exact C0 b B)))
    (replace_le_left (eq_symm_object (weak0 (capBase_formula b B))) hB)
  exact eq_trans_obj (Derives.impE (weak0 he) hg) (weak0 (capBase_formula b B))

theorem capGuard {n : Nat} (p b B : Term n) :
    Derives [] (.le (quaternary cappedStep (cappedT p b B) p b B) B) :=
  replace_le_left (eq_symm_object (capStep_exact _ _ _ _)) (Derives.andL (cap_bound B (mulT b (cappedT p b B))))

theorem appY3_exact (f : Code 3) (t : Term 3) :
    appY f t = ternary f t (.var 1) (.var 2) := by
  unfold appY ternary
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      have he : j=0 := by apply Fin.ext; omega
      subst j; rfl

theorem appStep3_exact (f : Code 4) (t u : Term 3) :
    appStep f t u = quaternary f t u (.var 1) (.var 2) := by
  unfold appStep quaternary
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        have he : j=0 := by apply Fin.ext; omega
        subst j; rfl

theorem capEven_canonical : Derives [] (.imp (.not (.eq (.var 0) z))
  (.eq (appY cappedCode (mul two (.var 0))) (appStep cappedStep (appY cappedCode (.var 0)) (.var 0)))) := by
  have ha : Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z))
    (.le (appStep cappedStep (appY cappedCode (.var 0)) (.var 0)) (appY cappedB (mul two (.var 0)))))
    (.eq (appY cappedCode (mul two (.var 0))) (appStep cappedStep (appY cappedCode (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation cappedG cappedStep cappedStep cappedB _ (by simp [notationAxioms,cappedCode,yVar])
  have hg : Derives [] (.le (appStep cappedStep (appY cappedCode (.var 0)) (.var 0)) (appY cappedB (mul two (.var 0)))) :=
    by
      rw [appStep3_exact,appY3_exact,appY3_exact]
      exact replace_le_right (eq_symm_object (capBound_exact (mul two (.var 0 : Term 3)) (.var 1) (.var 2)))
        (capGuard (.var 0 : Term 3) (.var 1) (.var 2))
  apply Derives.impI
  exact Derives.impE (weak0 ha) (Derives.andI (Derives.hyp (by simp [embedOpen])) (weak0 hg))

theorem capOdd_canonical : Derives [] (.eq (appY cappedCode (succ (mul two (.var 0))))
  (appStep cappedStep (appY cappedCode (.var 0)) (.var 0))) := by
  have ha : Derives [] (embedOpen (.imp
    (.le (appStep cappedStep (appY cappedCode (.var 0)) (.var 0)) (appY cappedB (succ (mul two (.var 0)))))
    (.eq (appY cappedCode (succ (mul two (.var 0)))) (appStep cappedStep (appY cappedCode (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation cappedG cappedStep cappedStep cappedB _ (by simp [notationAxioms,cappedCode,yVar])
  have hg : Derives [] (.le (appStep cappedStep (appY cappedCode (.var 0)) (.var 0)) (appY cappedB (succ (mul two (.var 0))))) :=
    by
      rw [appStep3_exact,appY3_exact,appY3_exact]
      exact replace_le_right (eq_symm_object (capBound_exact (succ (mul two (.var 0 : Term 3))) (.var 1) (.var 2)))
        (capGuard (.var 0 : Term 3) (.var 1) (.var 2))
  exact Derives.impE ha hg

theorem cap_args_step {n : Nat} (p b B : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases b (fun _=>B))) (appStep cappedStep t u) =
      quaternary cappedStep (substTerm (Fin.cases p (Fin.cases b (fun _=>B))) t)
        (substTerm (Fin.cases p (Fin.cases b (fun _=>B))) u) b B := by
  unfold appStep quaternary
  change Term.app cappedStep _ = Term.app cappedStep _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases <;> rfl

theorem capped_even {n : Nat} (p b B : Term n) :
    Derives [] (.imp (.not (.eq p C0)) (.eq (cappedT (mulT C2 p) b B) (capT B (mulT b (cappedT p b B))))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases b (fun _=>B))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s capEven_canonical
  have h' : Derives [] (.imp (.not (.eq p C0))
      (.eq (cappedT (mulT C2 p) b B) (quaternary cappedStep (cappedT p b B) p b B))) := by
    simpa only [List.map_nil,subst,wit_args_Y,cap_args_step,subst_mul_hist,subst_two_hist,
      subst_zero_hist,substTerm,h0,cappedT,mulT_eq,s] using hs
  apply Derives.impI
  exact eq_trans_obj (Derives.impE (weak0 h') (Derives.hyp (by simp)))
    (weak0 (capStep_exact _ _ _ _))

theorem capped_odd {n : Nat} (p b B : Term n) :
    Derives [] (.eq (cappedT (succT (mulT C2 p)) b B) (capT B (mulT b (cappedT p b B)))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases b (fun _=>B))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s capOdd_canonical
  have hsucc (t : Term 3) : substTerm s (succ t)=succT (substTerm s t) := rfl
  have h' : Derives [] (.eq (cappedT (succT (mulT C2 p)) b B)
      (quaternary cappedStep (cappedT p b B) p b B)) := by
    simpa only [List.map_nil,subst,wit_args_Y,cap_args_step,subst_mul_hist,subst_two_hist,
      hsucc,substTerm,h0,cappedT,mulT_eq,s] using hs
  exact eq_trans_obj h' (capStep_exact _ _ _ _)

theorem capped_congr {n : Nat} {Γ : List (Form n)} (q p b B : Term n)
    (he : Derives Γ (.eq q p)) : Derives Γ (.eq (cappedT q b B) (cappedT p b B)) := by
  let P : Form (n+1) := .eq (weaken (cappedT q b B)) (cappedT (.var 0) (weaken b) (weaken B))
  have hp (t : Term n) : instanceOf P t = .eq (cappedT q b B) (cappedT t b B) := by
    unfold P instanceOf subst; rw [subst_weaken_term]
    simp only [cappedT,subst_ternary,subst_weaken_term,substTerm]
    rfl
  rw [←hp p]
  apply Derives.eqReplace P q p he
  rw [hp q]; exact Derives.eqRefl _

-- The recurrence is unconditional on every nonzero actual carrier, with
-- no unstated notation guard; cap bound is now actually proved above.
theorem capped_half {n : Nat} (q b B : Term n) :
    Derives [] (.imp (.not (.eq q C0))
      (.eq (cappedT q b B) (capT B (mulT b (cappedT (mspT q C1) b B))))) := by
  apply Derives.impI
  let p := mspT q C1
  let Γ : List (Form n) := [.not (.eq q C0)]
  have hn : Derives Γ (.not (.eq q C0)) := Derives.hyp (by simp [Γ])
  have hp : Derives [] (.or (.eq q (mulT C2 p)) (.eq q (succT (mulT C2 p)))) := by
    simpa only [p,mulT_eq,msT_eq] using parity_obj q
  apply Derives.orE (weak0 hp)
  · let Δ := .eq q (mulT C2 p)::Γ
    have he : Derives Δ (.eq q (mulT C2 p)) := Derives.hyp (by simp [Δ])
    have hn' : Derives Δ (.not (.eq p C0)) := by
      apply Derives.notI
      have hz : Derives (.eq p C0::Δ) (.eq p C0) := Derives.hyp (by simp)
      have hz' := eq_trans_obj (binary_congr_right .mul C2 p C0 hz) (weak0 (mul_zero_obj C2))
      exact Derives.notE (wcons _ (wcons _ hn)) (eq_trans_obj (wcons _ he) hz')
    exact eq_trans_obj (capped_congr q _ b B he) (Derives.impE (weak0 (capped_even p b B)) hn')
  · have he : Derives (.eq q (succT (mulT C2 p))::Γ) (.eq q (succT (mulT C2 p))) := Derives.hyp (by simp)
    exact eq_trans_obj (capped_congr q _ b B he) (weak0 (capped_odd p b B))

-- Basic primitive arithmetic, needed to compare different capped clocks.
-- All ordinary successor IND instances below are in the exact printed
-- primitive-L fragment, rather than an induction axiom for new FP terms.
theorem baseAdd {n : Nat} {a b : Term n} (ha : BaseTerm a) (hb : BaseTerm b) :
    BaseTerm (addT a b) := by
  apply BaseTerm.add; intro j; cases j using Fin.cases
  · exact ha
  · exact hb

theorem baseMul {n : Nat} {a b : Term n} (ha : BaseTerm a) (hb : BaseTerm b) :
    BaseTerm (mulT a b) := by
  apply BaseTerm.mul; intro j; cases j using Fin.cases
  · exact ha
  · exact hb

def addRMonoF {n : Nat} (a x y : Term n) : Form n :=
  .imp (.le x y) (.le (addT a x) (addT a y))

def addRMonoO : OpenFormula 3 :=
  .imp (.le (.var 2) (.var 0)) (.le (addT (.var 1) (.var 2)) (addT (.var 1) (.var 0)))

theorem addRMonoO_base : BaseOpen addRMonoO :=
  BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.le (baseAdd (BaseTerm.var _) (BaseTerm.var _)) (baseAdd (BaseTerm.var _) (BaseTerm.var _)))

theorem addR_base {n : Nat} (a x : Term n) : Derives [] (addRMonoF a x C0) := by
  apply Derives.impI
  have h : Derives [.le x C0] (.le x C0) := Derives.hyp (by simp)
  have he := Derives.impE (weak0 (zeroLe_source x)) h
  exact replace_le_left (eq_symm_object (binary_congr_right .add a x C0 he)) (weak0 (refl_source (addT a C0)))

theorem addR_step {n : Nat} (a x y : Term n) :
    Derives [] (.imp (addRMonoF a x y) (addRMonoF a x (succT y))) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form n) := [.le x (succT y),addRMonoF a x y]
  have h : Derives Γ (.le x (succT y)) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (addRMonoF a x y) := Derives.hyp (by simp [Γ])
  apply Derives.orE (Derives.impE (weak0 (discrete_source x y)) h)
  · have hl : Derives (.le x y::Γ) (.le x y) := Derives.hyp (by simp)
    have hp := Derives.impE (wcons _ ih) hl
    exact replace_le_right (eq_symm_object (weak0 (add_succ_obj a y))) (mono_apply _ _ hp)
  · have he : Derives (.eq x (succT y)::Γ) (.eq x (succT y)) := Derives.hyp (by simp)
    exact replace_le_left (eq_symm_object (binary_congr_right .add a x (succT y) he)) (weak0 (refl_source (addT a (succT y))))

theorem addR_closed : Derives [] (.all (embedOpen addRMonoO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addRMonoO addRMonoO_base)) ?_) ?_
  · simpa only [pindBase,addRMonoO,addRMonoF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,addT]
      using addR_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [addRMonoO,addRMonoF,embedOpen,sindStep,subst,subst_binary,substTerm,addT]
      using addR_step (.var 1 : Term 3) (.var 2) (.var 0)

theorem addR_source {n : Nat} (a x y : Term n) : Derives [] (addRMonoF a x y) := by
  have h := reopen_first _ addR_closed
  change Derives [] (addRMonoF (.var 1 : Term 3) (.var 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases y (Fin.cases a (fun _=>x))) h
  simpa only [List.map_nil,addRMonoF,subst,subst_binary,substTerm,addT] using hs

def addLMonoF {n : Nat} (a x y : Term n) : Form n :=
  .imp (.le x y) (.le (addT x a) (addT y a))
def addLMonoO : OpenFormula 3 :=
  .imp (.le (.var 1) (.var 2)) (.le (addT (.var 1) (.var 0)) (addT (.var 2) (.var 0)))

theorem addLMonoO_base : BaseOpen addLMonoO :=
  BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.le (baseAdd (BaseTerm.var _) (BaseTerm.var _)) (baseAdd (BaseTerm.var _) (BaseTerm.var _)))

theorem addL_base {n : Nat} (x y : Term n) : Derives [] (addLMonoF C0 x y) := by
  apply Derives.impI
  have h : Derives [.le x y] (.le x y) := Derives.hyp (by simp)
  exact replace_le_right (eq_symm_object (weak0 (add_zero_obj y)))
    (replace_le_left (eq_symm_object (weak0 (add_zero_obj x))) h)

theorem addL_step {n : Nat} (a x y : Term n) :
    Derives [] (.imp (addLMonoF a x y) (addLMonoF (succT a) x y)) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form n) := [.le x y,addLMonoF a x y]
  have h : Derives Γ (.le x y) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (addLMonoF a x y) := Derives.hyp (by simp [Γ])
  have hp := Derives.impE ih h
  have hshift := Derives.impE (Derives.andR (weak0 (shift_source (addT x a) (addT y a)))) hp
  exact replace_le_right (eq_symm_object (weak0 (add_succ_obj y a)))
    (replace_le_left (eq_symm_object (weak0 (add_succ_obj x a))) hshift)

theorem addL_closed : Derives [] (.all (embedOpen addLMonoO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addLMonoO addLMonoO_base)) ?_) ?_
  · simpa only [pindBase,addLMonoO,addLMonoF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,addT]
      using addL_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [addLMonoO,addLMonoF,embedOpen,sindStep,subst,subst_binary,substTerm,addT]
      using addL_step (.var 0 : Term 3) (.var 1) (.var 2)

theorem addL_source {n : Nat} (a x y : Term n) : Derives [] (addLMonoF a x y) := by
  have h := reopen_first _ addL_closed
  change Derives [] (addLMonoF (.var 0 : Term 3) (.var 1) (.var 2)) at h
  have hs := Derives.sub (Fin.cases a (Fin.cases x (fun _=>y))) h
  simpa only [List.map_nil,addLMonoF,subst,subst_binary,substTerm,addT] using hs

theorem add_mono {n : Nat} {Γ : List (Form n)} (x y a b : Term n)
    (h : Derives Γ (.le x y)) (g : Derives Γ (.le a b)) :
    Derives Γ (.le (addT x a) (addT y b)) :=
  le_trans _ _ _ (Derives.impE (weak0 (addL_source a x y)) h)
    (Derives.impE (weak0 (addR_source y a b)) g)

def mulRMonoF {n : Nat} (a x y : Term n) : Form n :=
  .imp (.le x y) (.le (mulT a x) (mulT a y))
def mulRMonoO : OpenFormula 3 :=
  .imp (.le (.var 2) (.var 0)) (.le (mulT (.var 1) (.var 2)) (mulT (.var 1) (.var 0)))
theorem mulRMonoO_base : BaseOpen mulRMonoO :=
  BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.le (baseMul (BaseTerm.var _) (BaseTerm.var _)) (baseMul (BaseTerm.var _) (BaseTerm.var _)))

theorem mulR_base {n : Nat} (a x : Term n) : Derives [] (mulRMonoF a x C0) := by
  apply Derives.impI
  have h : Derives [.le x C0] (.le x C0) := Derives.hyp (by simp)
  have he := Derives.impE (weak0 (zeroLe_source x)) h
  exact replace_le_left (eq_symm_object (binary_congr_right .mul a x C0 he)) (weak0 (refl_source (mulT a C0)))

theorem mulR_step {n : Nat} (a x y : Term n) :
    Derives [] (.imp (mulRMonoF a x y) (mulRMonoF a x (succT y))) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form n) := [.le x (succT y),mulRMonoF a x y]
  have h : Derives Γ (.le x (succT y)) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (mulRMonoF a x y) := Derives.hyp (by simp [Γ])
  apply Derives.orE (Derives.impE (weak0 (discrete_source x y)) h)
  · have hl : Derives (.le x y::Γ) (.le x y) := Derives.hyp (by simp)
    have hp := Derives.impE (wcons _ ih) hl
    have hb := Derives.andL (weak0 (addBounds_source (mulT a y) a) :
      Derives (.le x y::Γ) (addBoundsF (mulT a y) a))
    exact replace_le_right (eq_symm_object (weak0 (mul_succ_obj a y))) (le_trans _ _ _ hp hb)
  · have he : Derives (.eq x (succT y)::Γ) (.eq x (succT y)) := Derives.hyp (by simp)
    exact replace_le_left (eq_symm_object (binary_congr_right .mul a x (succT y) he)) (weak0 (refl_source (mulT a (succT y))))

theorem mulR_closed : Derives [] (.all (embedOpen mulRMonoO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulRMonoO mulRMonoO_base)) ?_) ?_
  · simpa only [pindBase,mulRMonoO,mulRMonoF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,mulT]
      using mulR_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [mulRMonoO,mulRMonoF,embedOpen,sindStep,subst,subst_binary,substTerm,mulT]
      using mulR_step (.var 1 : Term 3) (.var 2) (.var 0)

theorem mulR_source {n : Nat} (a x y : Term n) : Derives [] (mulRMonoF a x y) := by
  have h := reopen_first _ mulR_closed
  change Derives [] (mulRMonoF (.var 1 : Term 3) (.var 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases y (Fin.cases a (fun _=>x))) h
  simpa only [List.map_nil,mulRMonoF,subst,subst_binary,substTerm,mulT] using hs

def mulLMonoF {n : Nat} (a x y : Term n) : Form n :=
  .imp (.le x y) (.le (mulT x a) (mulT y a))
def mulLMonoO : OpenFormula 3 :=
  .imp (.le (.var 1) (.var 2)) (.le (mulT (.var 1) (.var 0)) (mulT (.var 2) (.var 0)))
theorem mulLMonoO_base : BaseOpen mulLMonoO :=
  BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.le (baseMul (BaseTerm.var _) (BaseTerm.var _)) (baseMul (BaseTerm.var _) (BaseTerm.var _)))

theorem mulL_base {n : Nat} (x y : Term n) : Derives [] (mulLMonoF C0 x y) := by
  apply Derives.impI
  exact replace_le_right (eq_symm_object (weak0 (mul_zero_obj y)))
    (replace_le_left (eq_symm_object (weak0 (mul_zero_obj x))) (weak0 (refl_source C0)))

theorem mulL_step {n : Nat} (a x y : Term n) :
    Derives [] (.imp (mulLMonoF a x y) (mulLMonoF (succT a) x y)) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form n) := [.le x y,mulLMonoF a x y]
  have h : Derives Γ (.le x y) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (mulLMonoF a x y) := Derives.hyp (by simp [Γ])
  have hp := Derives.impE ih h
  have hm := add_mono _ _ _ _ hp h
  exact replace_le_right (eq_symm_object (weak0 (mul_succ_obj y a)))
    (replace_le_left (eq_symm_object (weak0 (mul_succ_obj x a))) hm)

theorem mulL_closed : Derives [] (.all (embedOpen mulLMonoO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulLMonoO mulLMonoO_base)) ?_) ?_
  · simpa only [pindBase,mulLMonoO,mulLMonoF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,mulT]
      using mulL_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [mulLMonoO,mulLMonoF,embedOpen,sindStep,subst,subst_binary,substTerm,mulT]
      using mulL_step (.var 0 : Term 3) (.var 1) (.var 2)

theorem mulL_source {n : Nat} (a x y : Term n) : Derives [] (mulLMonoF a x y) := by
  have h := reopen_first _ mulL_closed
  change Derives [] (mulLMonoF (.var 0 : Term 3) (.var 1) (.var 2)) at h
  have hs := Derives.sub (Fin.cases a (Fin.cases x (fun _=>y))) h
  simpa only [List.map_nil,mulLMonoF,subst,subst_binary,substTerm,mulT] using hs

theorem mul_mono {n : Nat} {Γ : List (Form n)} (x y a b : Term n)
    (h : Derives Γ (.le x y)) (g : Derives Γ (.le a b)) :
    Derives Γ (.le (mulT x a) (mulT y b)) :=
  le_trans _ _ _ (Derives.impE (weak0 (mulL_source a x y)) h)
    (Derives.impE (weak0 (mulR_source y a b)) g)

theorem capValue_congr {n : Nat} {Γ : List (Form n)} (B x y : Term n)
    (he : Derives Γ (.eq x y)) : Derives Γ (.eq (capT B x) (capT B y)) :=
  choose_congr _ _ _ _ _ _ (binary_congr_right lessCode B x y he) (Derives.eqRefl B) he

-- Saturating a multiplicative input before multiplication is exact.
-- Zero multiplier is handled explicitly; no positive-factor assumption.
theorem cap_mul_inside {n : Nat} (C b x : Term n) :
    Derives [] (.eq (capT C (mulT b (capT C x))) (capT C (mulT b x))) := by
  apply Derives.orE (weak0 (total_source x C))
  · have h : Derives [.le x C] (.le x C) := Derives.hyp (by simp)
    exact capValue_congr C _ _ (binary_congr_right .mul b _ _ (Derives.impE (weak0 (cap_small C x)) h))
  · let Γ : List (Form n) := [.le C x]
    have h : Derives Γ (.le C x) := Derives.hyp (by simp [Γ])
    have he := Derives.impE (weak0 (cap_large C x)) h
    apply Derives.orE (weak0 (em_obj (.eq b C0)))
    · have hz : Derives (.eq b C0::Γ) (.eq b C0) := Derives.hyp (by simp)
      have hz1 := eq_trans_obj (binary_congr_left .mul b C0 (capT C x) hz)
        (Derives.andL (Derives.andR (weak0 (numArith_at (capT C x)))))
      have hz2 := eq_trans_obj (binary_congr_left .mul b C0 x hz)
        (Derives.andL (Derives.andR (weak0 (numArith_at x))))
      exact capValue_congr C _ _ (eq_trans_obj hz1 (eq_symm_object hz2))
    · let Δ : List (Form n) := .not (.eq b C0)::Γ
      have hn : Derives Δ (.not (.eq b C0)) := Derives.hyp (by simp [Δ])
      have hn' : Derives Δ (.not (.eq C0 b)) := by
        apply Derives.notI
        exact Derives.notE (wcons _ hn) (eq_symm_object (Derives.hyp (by simp)))
      have hb : Derives Δ (.le C1 b) := succ_le_intro C0 b (weak0 (zero_le_term b)) hn'
      have h1 : Derives Δ (.le C (mulT b x)) :=
        replace_le_left (Derives.andR (Derives.andR (weak0 (numArith_at C))))
          (mul_mono C1 b C x hb (wcons _ h))
      have h2 : Derives Δ (.le C (mulT b (capT C x))) :=
        replace_le_left (Derives.andR (Derives.andR (weak0 (numArith_at C))))
          (mul_mono C1 b C (capT C x) hb
            (replace_le_right (eq_symm_object (wcons _ he)) (weak0 (refl_source C))))
      exact eq_trans_obj (Derives.impE (weak0 (cap_large C (mulT b (capT C x)))) h2)
        (eq_symm_object (Derives.impE (weak0 (cap_large C (mulT b x))) h1))

def cappedMonoF {n : Nat} (q b B a D : Term n) : Form n :=
  .imp (.and (.le C1 B) (.and (.le B D) (.le b a)))
    (.le (cappedT q b B) (cappedT q a D))

theorem cappedMono_base {n : Nat} (b B a D : Term n) : Derives [] (cappedMonoF C0 b B a D) := by
  apply Derives.impI
  let Γ : List (Form n) := [.and (.le C1 B) (.and (.le B D) (.le b a))]
  have h : Derives Γ (.and (.le C1 B) (.and (.le B D) (.le b a))) := Derives.hyp (by simp [Γ])
  have hB := Derives.andL h
  have hD := le_trans _ _ _ hB (Derives.andL (Derives.andR h))
  have hx := Derives.impE (weak0 (capped_zero b B)) hB
  have hy := Derives.impE (weak0 (capped_zero a D)) hD
  exact replace_le_right (eq_symm_object hy) (replace_le_left (eq_symm_object hx) (weak0 (refl_source C1)))

theorem cappedMono_half {n : Nat} (q b B a D : Term n) :
    Derives [] (.imp (cappedMonoF (mspT q C1) b B a D) (cappedMonoF q b B a D)) := by
  apply Derives.impI; apply Derives.impI
  let p := mspT q C1
  let H : Form n := .and (.le C1 B) (.and (.le B D) (.le b a))
  let Γ : List (Form n) := [H,cappedMonoF p b B a D]
  have h : Derives Γ H := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (cappedMonoF p b B a D) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hb : Derives (.eq q C0::Γ) (.le (cappedT C0 b B) (cappedT C0 a D)) :=
      Derives.impE (weak0 (cappedMono_base b B a D)) (wcons _ h)
    exact replace_le_right (eq_symm_object (capped_congr q C0 a D he))
      (replace_le_left (eq_symm_object (capped_congr q C0 b B he)) hb)
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hx := Derives.impE (weak0 (capped_half q b B)) hn
    have hy := Derives.impE (weak0 (capped_half q a D)) hn
    have hp : Derives Δ (.le (cappedT p b B) (cappedT p a D)) :=
      Derives.impE (wcons _ ih) (wcons _ h)
    have hm := mul_mono _ _ _ _ (wcons _ (Derives.andR (Derives.andR h))) hp
    have hc := Derives.impE (weak0 (cap_mono B D (mulT b (cappedT p b B)) (mulT a (cappedT p a D))))
      (Derives.andI (wcons _ (Derives.andL (Derives.andR h))) hm)
    exact replace_le_right (eq_symm_object hy) (replace_le_left (eq_symm_object hx) hc)

def cappedMonoO : OpenFormula 5 :=
  .imp (.and (.le C1 (.var 2)) (.and (.le (.var 2) (.var 4)) (.le (.var 1) (.var 3))))
    (.le (cappedT (.var 0) (.var 1) (.var 2)) (cappedT (.var 0) (.var 3) (.var 4)))

theorem cappedMono_sub {n m : Nat} (s : Sub n m) (q b B a D : Term n) :
    subst s (cappedMonoF q b B a D) =
      cappedMonoF (substTerm s q) (substTerm s b) (substTerm s B) (substTerm s a) (substTerm s D) := by
  simp only [cappedMonoF,cappedT,subst,subst_ternary,subst_const_one]

theorem cappedMono_paid : Derives [] (.all (embedOpen cappedMonoO)) := by
  have hE : embedOpen cappedMonoO = cappedMonoF (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction cappedMonoO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,cappedMono_sub]
    exact cappedMono_base _ _ _ _
  · apply Derives.allI
    unfold pindParent; rw [hE,cappedMono_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using
      cappedMono_half (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4)

theorem cappedMono_at {n : Nat} (q b B a D : Term n) : Derives [] (cappedMonoF q b B a D) := by
  have h := reopen_first _ cappedMono_paid
  change Derives [] (cappedMonoF (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4)) at h
  have hs := Derives.sub (Fin.cases q (Fin.cases b (Fin.cases B (Fin.cases a (fun _=>D))))) h
  rw [cappedMono_sub] at hs
  exact hs

def cappedNestedF {n : Nat} (q b C B : Term n) : Form n :=
  .imp (.and (.le C1 C) (.le C B)) (.eq (capT C (cappedT q b B)) (cappedT q b C))

theorem cappedNested_base {n : Nat} (b C B : Term n) : Derives [] (cappedNestedF C0 b C B) := by
  apply Derives.impI
  have h : Derives [.and (.le C1 C) (.le C B)] (.and (.le C1 C) (.le C B)) := Derives.hyp (by simp)
  have hC := Derives.andL h
  have hB := le_trans _ _ _ hC (Derives.andR h)
  have hx := Derives.impE (weak0 (capped_zero b B)) hB
  have hy := Derives.impE (weak0 (capped_zero b C)) hC
  exact eq_trans_obj (capValue_congr C _ _ hx)
    (eq_trans_obj (Derives.impE (weak0 (cap_small C C1)) hC) (eq_symm_object hy))

theorem cappedNested_half {n : Nat} (q b C B : Term n) :
    Derives [] (.imp (cappedNestedF (mspT q C1) b C B) (cappedNestedF q b C B)) := by
  apply Derives.impI; apply Derives.impI
  let p := mspT q C1
  let H : Form n := .and (.le C1 C) (.le C B)
  let Γ : List (Form n) := [H,cappedNestedF p b C B]
  have h : Derives Γ H := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (cappedNestedF p b C B) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hb : Derives (.eq q C0::Γ) (.eq (capT C (cappedT C0 b B)) (cappedT C0 b C)) :=
      Derives.impE (weak0 (cappedNested_base b C B)) (wcons _ h)
    exact eq_trans_obj (capValue_congr C _ _ (capped_congr q C0 b B he))
      (eq_trans_obj hb (eq_symm_object (capped_congr q C0 b C he)))
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hB := Derives.impE (weak0 (capped_half q b B)) hn
    have hC := Derives.impE (weak0 (capped_half q b C)) hn
    have hp : Derives Δ (.eq (capT C (cappedT p b B)) (cappedT p b C)) :=
      Derives.impE (wcons _ ih) (wcons _ h)
    have h1 := capValue_congr C _ _ hB
    have h2 : Derives Δ (.eq (capT C (capT B (mulT b (cappedT p b B)))) (capT C (mulT b (cappedT p b B)))) :=
      Derives.impE (weak0 (cap_nested C B (mulT b (cappedT p b B)))) (wcons _ (Derives.andR h))
    have h3 : Derives Δ (.eq (capT C (mulT b (cappedT p b B))) (capT C (mulT b (capT C (cappedT p b B))))) :=
      eq_symm_object (weak0 (cap_mul_inside C b (cappedT p b B)))
    have h4 := capValue_congr C _ _ (binary_congr_right .mul b _ _ hp)
    exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 (eq_trans_obj h4 (eq_symm_object hC))))

def cappedNestedO : OpenFormula 4 :=
  .imp (.and (.le C1 (.var 2)) (.le (.var 2) (.var 3)))
    (.eq (capT (.var 2) (cappedT (.var 0) (.var 1) (.var 3))) (cappedT (.var 0) (.var 1) (.var 2)))

theorem cap_sub {n m : Nat} (s : Sub n m) (C x : Term n) :
    substTerm s (capT C x) = capT (substTerm s C) (substTerm s x) := by
  unfold capT chooseT lessT negT mulT addT
  simp only [subst_binary,subst_unary,subst_succT]

theorem cappedNested_sub {n m : Nat} (s : Sub n m) (q b C B : Term n) :
    subst s (cappedNestedF q b C B) =
      cappedNestedF (substTerm s q) (substTerm s b) (substTerm s C) (substTerm s B) := by
  simp only [cappedNestedF,cappedT,subst,cap_sub,subst_ternary,subst_const_one]

theorem cappedNested_paid : Derives [] (.all (embedOpen cappedNestedO)) := by
  have hE : embedOpen cappedNestedO = cappedNestedF (.var 0 : Term 4) (.var 1) (.var 2) (.var 3) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction cappedNestedO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,cappedNested_sub]
    exact cappedNested_base _ _ _
  · apply Derives.allI
    unfold pindParent; rw [hE,cappedNested_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using
      cappedNested_half (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)

theorem cappedNested_at {n : Nat} (q b C B : Term n) : Derives [] (cappedNestedF q b C B) := by
  have h := reopen_first _ cappedNested_paid
  change Derives [] (cappedNestedF (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)) at h
  have hs := Derives.sub (Fin.cases q (Fin.cases b (Fin.cases C (fun _=>B)))) h
  rw [cappedNested_sub] at hs
  exact hs

-- Transfer actual attained old cap to a larger base and larger ceiling,
-- still with the same internal paid degree. No uncapped power is formed.
def capAttainedLowerF {n : Nat} (q b T a B : Term n) : Form n :=
  .imp (.and (.eq (cappedT q b T) T)
    (.and (.le C1 T) (.and (.le T B) (.le b a))))
    (.le T (cappedT q a B))

theorem capAttainedLower_source {n : Nat} (q b T a B : Term n) :
    Derives [] (capAttainedLowerF q b T a B) := by
  apply Derives.impI
  let H : Form n := .and (.eq (cappedT q b T) T)
      (.and (.le C1 T) (.and (.le T B) (.le b a)))
  have h : Derives [H] H := Derives.hyp (by simp)
  exact replace_le_left (Derives.andL h)
    (Derives.impE (weak0 (cappedMono_at q b T a B)) (Derives.andR h))

def capAttainedTransferF {n : Nat} (q b T a S : Term n) : Form n :=
  .imp (.and (.eq (cappedT q b T) T)
    (.and (.le C1 S) (.and (.le S T) (.le b a))))
    (.eq (cappedT q a S) S)

theorem capAttainedTransfer_source {n : Nat} (q b T a S : Term n) :
    Derives [] (capAttainedTransferF q b T a S) := by
  apply Derives.impI
  let H : Form n := .and (.eq (cappedT q b T) T)
    (.and (.le C1 S) (.and (.le S T) (.le b a)))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hS := Derives.andL (Derives.andR h)
  have hST := Derives.andL (Derives.andR (Derives.andR h))
  have hba := Derives.andR (Derives.andR (Derives.andR h))
  have hT := le_trans _ _ _ hS hST
  have hLower : Derives [H] (.le T (cappedT q a T)) :=
    Derives.impE (weak0 (capAttainedLower_source q b T a T))
      (Derives.andI (Derives.andL h) (Derives.andI hT (Derives.andI (weak0 (refl_source T)) hba)))
  have hUpper : Derives [H] (.le (cappedT q a T) T) := weak0 (capped_bound q a T)
  have he := Derives.impE (weak0 (anti_source _ _)) (Derives.andI hUpper hLower)
  have hn := Derives.impE (weak0 (cappedNested_at q a S T)) (Derives.andI hS hST)
  exact eq_trans_obj (eq_symm_object hn)
    (eq_trans_obj (capValue_congr S _ _ he) (Derives.impE (weak0 (cap_large S T)) hST))

theorem archived_capMono : Archived.PrintedProvable
    (Archived.closeAll (.all (embedOpen cappedMonoO))) := exact_archived_transfer _ cappedMono_paid
theorem archived_capNested : Archived.PrintedProvable
    (Archived.closeAll (.all (embedOpen cappedNestedO))) := exact_archived_transfer _ cappedNested_paid
theorem archived_capAttainedTransfer : Archived.PrintedProvable
    (Archived.closeAll (capAttainedTransferF (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4))) :=
  exact_archived_transfer _ (capAttainedTransfer_source _ _ _ _ _)

#print axioms cap_small
#print axioms cap_large
#print axioms cap_bound
#print axioms cap_lower
#print axioms cap_mono
#print axioms cap_nested
#print axioms capStep_exact
#print axioms capped_bound
#print axioms capped_zero
#print axioms capped_even
#print axioms capped_odd
#print axioms capped_half
#print axioms addR_closed
#print axioms addL_closed
#print axioms add_mono
#print axioms mulR_closed
#print axioms mulL_closed
#print axioms mul_mono
#print axioms capValue_congr
#print axioms cap_mul_inside
#print axioms cappedMono_half
#print axioms cappedMono_paid
#print axioms cappedMono_at
#print axioms cappedNested_half
#print axioms cappedNested_paid
#print axioms cappedNested_at
#print axioms capAttainedLower_source
#print axioms capAttainedTransfer_source
#print axioms archived_capMono
#print axioms archived_capNested
#print axioms archived_capAttainedTransfer
end
end D2154
