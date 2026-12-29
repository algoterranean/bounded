namespace D2162
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2154
noncomputable section
set_option maxHeartbeats 8000000

theorem positive_of_nonzero {n : Nat} {Γ : List (Form n)} (a : Term n)
    (h : Derives Γ (.not (.eq a C0))) : Derives Γ (.le C1 a) := by
  have h' : Derives Γ (.not (.eq C0 a)) := by
    apply Derives.notI
    exact Derives.notE (wcons _ h) (eq_symm_object (Derives.hyp (by simp)))
  exact succ_le_intro C0 a (weak0 (zero_le_term a)) h'

def doubleGrowF {n : Nat} (a : Term n) : Form n :=
  .imp (.le C1 a) (.le (succT a) (mulT C2 a))
def doubleGrowO : OpenFormula 1 :=
  .imp (.le C1 (.var 0)) (.le (succT (.var 0)) (mulT C2 (.var 0)))
theorem doubleGrowO_base : BaseOpen doubleGrowO := by
  have h0 : BaseTerm (C0 : Term 1) := BaseTerm.zero _
  have h1 : BaseTerm (C1 : Term 1) := BaseTerm.succ _ (fun _=>h0)
  have h2 : BaseTerm (C2 : Term 1) := BaseTerm.succ _ (fun _=>h1)
  exact BaseOpen.imp (BaseOpen.le h1 (BaseTerm.var _))
    (BaseOpen.le (BaseTerm.succ _ (fun _=>BaseTerm.var _)) (baseMul h2 (BaseTerm.var _)))
theorem doubleGrow_base {n : Nat} : Derives [] (doubleGrowF (C0 : Term n)) := by
  apply Derives.impI
  have h : Derives [.le C1 (C0:Term n)] (.le C1 C0) := Derives.hyp (by simp)
  exact Derives.falseE (Derives.notE (succ_not_le_self (C0:Term n)) h)
theorem doubleGrow_step {n : Nat} (a : Term n) :
    Derives [] (.imp (doubleGrowF a) (doubleGrowF (succT a))) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form n) := [.le C1 (succT a),doubleGrowF a]
  have ih : Derives Γ (doubleGrowF a) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq a C0)))
  · have he : Derives (.eq a C0::Γ) (.eq a C0) := Derives.hyp (by simp)
    have hL := unary_congr_obj .succ _ _ (unary_congr_obj .succ _ _ he)
    have h21 : Derives [] (.eq (mulT (C2 : Term n) C1) C2) := by
      have ht := Derives.sub (Fin.elim0 : Sub 0 n) mul_21_obj
      simpa only [List.map_nil,subst,mulT,subst_binary,subst_c2,subst_const_one] using ht
    have hR := eq_trans_obj (binary_congr_right .mul C2 _ _ (unary_congr_obj .succ _ _ he)) (weak0 h21)
    exact replace_le_right (eq_symm_object hR) (replace_le_left (eq_symm_object hL) (weak0 (refl_source C2)))
  · let Δ := .not (.eq a C0)::Γ
    have hn : Derives Δ (.not (.eq a C0)) := Derives.hyp (by simp [Δ])
    have hp := Derives.impE (wcons _ ih) (positive_of_nonzero a hn)
    have hs := Derives.impE (Derives.andR (weak0 (shift_source (succT a) (mulT C2 a)))) hp
    exact replace_le_right (eq_symm_object (weak0 (double_succ_obj a))) (mono_apply _ _ hs)

theorem doubleGrow_closed : Derives [] (.all (embedOpen doubleGrowO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction doubleGrowO doubleGrowO_base)) ?_) ?_
  · simpa only [pindBase,doubleGrowO,doubleGrowF,embedOpen,instanceOf,subst,subst_binary,subst_const_one,
      subst_c2,subst_succT,substTerm,plug,mulT] using (doubleGrow_base : Derives [] (doubleGrowF (C0:Term 0)))
  · apply Derives.allI
    simpa only [doubleGrowO,doubleGrowF,embedOpen,sindStep,subst,subst_binary,subst_const_one,subst_c2,
      subst_succT,substTerm,mulT] using doubleGrow_step (.var 0 : Term 1)
theorem doubleGrow_at {n : Nat} (a : Term n) : Derives [] (doubleGrowF a) := by
  have h := reopen_first _ doubleGrow_closed
  change Derives [] (doubleGrowF (.var 0 : Term 1)) at h
  have hs := Derives.sub (fun _=>a) h
  simpa only [List.map_nil,doubleGrowF,subst,subst_binary,subst_const_one,subst_c2,subst_succT,substTerm,mulT] using hs

theorem factor_growth {n : Nat} {Γ : List (Form n)} (b x : Term n)
    (hb : Derives Γ (.le C2 b)) (hx : Derives Γ (.le C1 x)) :
    Derives Γ (.le (succT x) (mulT b x)) :=
  le_trans _ _ _ (Derives.impE (weak0 (doubleGrow_at x)) hx)
    (mul_mono C2 b x x hb (weak0 (refl_source x)))

def capGrowF {n : Nat} (q b B : Term n) : Form n :=
  .imp (.and (.le C1 B) (.le C2 b))
    (.le (capT B (succT (lenT q))) (cappedT q b B))

theorem capGrow_base {n : Nat} (b B : Term n) : Derives [] (capGrowF C0 b B) := by
  apply Derives.impI
  let H : Form n := .and (.le C1 B) (.le C2 b)
  have h : Derives [H] H := Derives.hyp (by simp)
  have hl : Derives [H] (.eq (succT (lenT (C0:Term n))) C1) :=
    unary_congr_obj .succ _ _ (weak0 len_zero_obj)
  have hc := Derives.andR (weak0 (cap_bound B (C1:Term n)) : Derives [H] (.and (.le (capT B C1) B) (.le (capT B C1) C1)))
  have hp := replace_le_left (eq_symm_object (capValue_congr B _ _ hl)) hc
  exact replace_le_right (eq_symm_object (Derives.impE (weak0 (capped_zero b B)) (Derives.andL h))) hp

theorem capGrow_step_local {n : Nat} {Γ : List (Form n)} (B i x : Term n)
    (h : Derives Γ (.le (capT B (succT i)) x)) :
    Derives Γ (.le (capT B (succT (succT i))) (capT B (succT x))) := by
  apply Derives.orE (weak0 (total_source (succT i) B))
  · let Δ := .le (succT i) B::Γ
    have hl : Derives Δ (.le (succT i) B) := Derives.hyp (by simp [Δ])
    have he := Derives.impE (weak0 (cap_small B (succT i))) hl
    have hi := replace_le_left he (wcons _ h)
    have hs := Derives.impE (Derives.andR (weak0 (shift_source (succT i) x))) hi
    exact Derives.impE (weak0 (cap_mono B B (succT (succT i)) (succT x)))
      (Derives.andI (weak0 (refl_source B)) hs)
  · let Δ := .le B (succT i)::Γ
    have hl : Derives Δ (.le B (succT i)) := Derives.hyp (by simp [Δ])
    have he := Derives.impE (weak0 (cap_large B (succT i))) hl
    have hi := replace_le_left he (wcons _ h)
    have hb : Derives Δ (.le (capT B (succT (succT i))) B) :=
      Derives.andL (weak0 (cap_bound B (succT (succT i))))
    exact cap_lower B (succT x) _ hb (le_trans _ _ _ hb (mono_apply B x hi))

theorem capGrow_half {n : Nat} (q b B : Term n) :
    Derives [] (.imp (capGrowF (mspT q C1) b B) (capGrowF q b B)) := by
  apply Derives.impI; apply Derives.impI
  let p := mspT q C1
  let H : Form n := .and (.le C1 B) (.le C2 b)
  let Γ : List (Form n) := [H,capGrowF p b B]
  have h : Derives Γ H := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (capGrowF p b B) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hg : Derives (.eq q C0::Γ) (.le (capT B (succT (lenT (C0:Term n)))) (cappedT C0 b B)) :=
      Derives.impE (weak0 (capGrow_base b B)) (wcons _ h)
    have hl := unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ he)
    exact replace_le_right (eq_symm_object (capped_congr q C0 b B he))
      (replace_le_left (eq_symm_object (capValue_congr B _ _ hl)) hg)
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hp : Derives Δ (.le (capT B (succT (lenT p))) (cappedT p b B)) :=
      Derives.impE (wcons _ ih) (wcons _ h)
    have hi : Derives Δ (.le C1 (succT (lenT p))) :=
      Derives.impE (Derives.andR (weak0 (shift_source C0 (lenT p)))) (weak0 (zero_le_term _))
    have hx := le_trans _ _ _ (cap_lower B _ _ (wcons _ (Derives.andL h)) hi) hp
    have hg := factor_growth b (cappedT p b B) (wcons _ (Derives.andR h)) hx
    have hc := capGrow_step_local B (lenT p) (cappedT p b B) hp
    have hm := Derives.impE (weak0 (cap_mono B B (succT (cappedT p b B)) (mulT b (cappedT p b B))))
      (Derives.andI (weak0 (refl_source B)) hg)
    have hq := Derives.impE (weak0 (capped_half q b B)) hn
    have hl := unary_congr_obj .succ _ _ (Derives.impE (weak0 (len_half_obj q)) hn)
    exact replace_le_right (eq_symm_object hq)
      (replace_le_left (eq_symm_object (capValue_congr B _ _ hl)) (le_trans _ _ _ hc hm))

def capGrowO : OpenFormula 3 :=
  .imp (.and (.le C1 (.var 2)) (.le C2 (.var 1)))
    (.le (capT (.var 2) (succT (lenT (.var 0)))) (cappedT (.var 0) (.var 1) (.var 2)))
theorem capGrow_sub {n m : Nat} (s : Sub n m) (q b B : Term n) :
    subst s (capGrowF q b B) = capGrowF (substTerm s q) (substTerm s b) (substTerm s B) := by
  simp only [capGrowF,cappedT,subst,cap_sub,subst_ternary,subst_const_one,subst_c2,subst_succT,subst_lenT]
theorem capGrow_paid : Derives [] (.all (embedOpen capGrowO)) := by
  have hE : embedOpen capGrowO = capGrowF (.var 0 : Term 3) (.var 1) (.var 2) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction capGrowO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,capGrow_sub]
    exact capGrow_base _ _
  · apply Derives.allI
    unfold pindParent; rw [hE,capGrow_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using capGrow_half (.var 0 : Term 3) (.var 1) (.var 2)
theorem capGrow_at {n : Nat} (q b B : Term n) : Derives [] (capGrowF q b B) := by
  have h := reopen_first _ capGrow_paid
  change Derives [] (capGrowF (.var 0 : Term 3) (.var 1) (.var 2)) at h
  have hs := Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) h
  rw [capGrow_sub] at hs
  exact hs
theorem archived_capGrow : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen capGrowO))) := by
  exact exact_archived_transfer _ capGrow_paid

-- Primitive addition associativity and right-distributive multiplication,
-- with genuine ordinary induction on the final operand.
def addAssocF {n : Nat} (a b c : Term n) : Form n :=
  .eq (addT (addT a b) c) (addT a (addT b c))
def addAssocO : OpenFormula 3 :=
  .eq (addT (addT (.var 1) (.var 2)) (.var 0)) (addT (.var 1) (addT (.var 2) (.var 0)))
theorem addAssocO_base : BaseOpen addAssocO :=
  BaseOpen.eq (baseAdd (baseAdd (BaseTerm.var _) (BaseTerm.var _)) (BaseTerm.var _))
    (baseAdd (BaseTerm.var _) (baseAdd (BaseTerm.var _) (BaseTerm.var _)))
theorem addAssoc_base {n : Nat} (a b : Term n) : Derives [] (addAssocF a b C0) :=
  eq_trans_obj (add_zero_obj (addT a b)) (eq_symm_object (binary_congr_right .add a _ _ (add_zero_obj b)))
theorem addAssoc_step {n : Nat} (a b c : Term n) :
    Derives [] (.imp (addAssocF a b c) (addAssocF a b (succT c))) := by
  apply Derives.impI
  have ih : Derives [addAssocF a b c] (addAssocF a b c) := Derives.hyp (by simp)
  have h1 : Derives [addAssocF a b c]
    (.eq (addT (addT a b) (succT c)) (succT (addT (addT a b) c))) := weak0 (add_succ_obj (addT a b) c)
  have h2 := unary_congr_obj .succ _ _ ih
  have h3 := eq_symm_object (weak0 (add_succ_obj a (addT b c)) :
    Derives [addAssocF a b c] (.eq (addT a (succT (addT b c))) (succT (addT a (addT b c)))))
  have h4 := binary_congr_right .add a _ _
    (eq_symm_object (weak0 (add_succ_obj b c) : Derives [addAssocF a b c] (.eq (addT b (succT c)) (succT (addT b c)))))
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 h4))
theorem addAssoc_closed : Derives [] (.all (embedOpen addAssocO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction addAssocO addAssocO_base)) ?_) ?_
  · simpa only [pindBase,addAssocO,addAssocF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,addT]
      using addAssoc_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [addAssocO,addAssocF,embedOpen,sindStep,subst,subst_binary,substTerm,addT] using
      addAssoc_step (.var 1 : Term 3) (.var 2) (.var 0)
theorem addAssoc_at {n : Nat} (a b c : Term n) : Derives [] (addAssocF a b c) := by
  have h := reopen_first _ addAssoc_closed
  change Derives [] (addAssocF (.var 1 : Term 3) (.var 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases c (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,addAssocF,subst,subst_binary,substTerm,addT] using hs

def distribF {n : Nat} (a b c : Term n) : Form n :=
  .eq (mulT a (addT b c)) (addT (mulT a b) (mulT a c))
def distribO : OpenFormula 3 :=
  .eq (mulT (.var 1) (addT (.var 2) (.var 0))) (addT (mulT (.var 1) (.var 2)) (mulT (.var 1) (.var 0)))
theorem distribO_base : BaseOpen distribO :=
  BaseOpen.eq (baseMul (BaseTerm.var _) (baseAdd (BaseTerm.var _) (BaseTerm.var _)))
    (baseAdd (baseMul (BaseTerm.var _) (BaseTerm.var _)) (baseMul (BaseTerm.var _) (BaseTerm.var _)))
theorem distrib_base {n : Nat} (a b : Term n) : Derives [] (distribF a b C0) := by
  have h1 := binary_congr_right .mul a _ _ (add_zero_obj b)
  have h2 := eq_symm_object (add_zero_obj (mulT a b))
  have h3 := binary_congr_right .add (mulT a b) _ _ (eq_symm_object (mul_zero_obj a))
  exact eq_trans_obj h1 (eq_trans_obj h2 h3)
theorem distrib_step {n : Nat} (a b c : Term n) :
    Derives [] (.imp (distribF a b c) (distribF a b (succT c))) := by
  apply Derives.impI
  let Γ : List (Form n) := [distribF a b c]
  have ih : Derives Γ (distribF a b c) := Derives.hyp (by simp [Γ])
  have h1 := binary_congr_right .mul a _ _ (weak0 (add_succ_obj b c) : Derives Γ _)
  have h2 : Derives Γ
    (.eq (mulT a (succT (addT b c))) (addT (mulT a (addT b c)) a)) := weak0 (mul_succ_obj a (addT b c))
  have h3 := binary_congr_left .add _ _ a ih
  have h4 : Derives Γ (addAssocF (mulT a b) (mulT a c) a) := weak0 (addAssoc_at _ _ _)
  have h5 := binary_congr_right .add (mulT a b) _ _ (eq_symm_object (weak0 (mul_succ_obj a c) : Derives Γ _))
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 (eq_trans_obj h4 h5)))
theorem distrib_closed : Derives [] (.all (embedOpen distribO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction distribO distribO_base)) ?_) ?_
  · simpa only [pindBase,distribO,distribF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,addT,mulT]
      using distrib_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [distribO,distribF,embedOpen,sindStep,subst,subst_binary,substTerm,addT,mulT] using
      distrib_step (.var 1 : Term 3) (.var 2) (.var 0)
theorem distrib_at {n : Nat} (a b c : Term n) : Derives [] (distribF a b c) := by
  have h := reopen_first _ distrib_closed
  change Derives [] (distribF (.var 1 : Term 3) (.var 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases c (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,distribF,subst,subst_binary,substTerm,addT,mulT] using hs

def mulAssocF {n : Nat} (a b c : Term n) : Form n :=
  .eq (mulT (mulT a b) c) (mulT a (mulT b c))
def mulAssocO : OpenFormula 3 :=
  .eq (mulT (mulT (.var 1) (.var 2)) (.var 0)) (mulT (.var 1) (mulT (.var 2) (.var 0)))
theorem mulAssocO_base : BaseOpen mulAssocO :=
  BaseOpen.eq (baseMul (baseMul (BaseTerm.var _) (BaseTerm.var _)) (BaseTerm.var _))
    (baseMul (BaseTerm.var _) (baseMul (BaseTerm.var _) (BaseTerm.var _)))
theorem mulAssoc_base {n : Nat} (a b : Term n) : Derives [] (mulAssocF a b C0) :=
  eq_trans_obj (mul_zero_obj (mulT a b))
    (eq_symm_object (eq_trans_obj (binary_congr_right .mul a _ _ (mul_zero_obj b)) (mul_zero_obj a)))
theorem mulAssoc_step {n : Nat} (a b c : Term n) :
    Derives [] (.imp (mulAssocF a b c) (mulAssocF a b (succT c))) := by
  apply Derives.impI
  let Γ : List (Form n) := [mulAssocF a b c]
  have ih : Derives Γ (mulAssocF a b c) := Derives.hyp (by simp [Γ])
  have h1 : Derives Γ (.eq (mulT (mulT a b) (succT c)) (addT (mulT (mulT a b) c) (mulT a b))) :=
    weak0 (mul_succ_obj (mulT a b) c)
  have h2 := binary_congr_left .add _ _ (mulT a b) ih
  have h3 := eq_symm_object (weak0 (distrib_at a (mulT b c) b) : Derives Γ _)
  have h4 := binary_congr_right .mul a _ _ (eq_symm_object (weak0 (mul_succ_obj b c) : Derives Γ _))
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 h4))
theorem mulAssoc_closed : Derives [] (.all (embedOpen mulAssocO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction mulAssocO mulAssocO_base)) ?_) ?_
  · simpa only [pindBase,mulAssocO,mulAssocF,embedOpen,instanceOf,subst,subst_binary,substTerm,plug,mulT]
      using mulAssoc_base (.var 0 : Term 2) (.var 1)
  · apply Derives.allI
    simpa only [mulAssocO,mulAssocF,embedOpen,sindStep,subst,subst_binary,substTerm,mulT] using
      mulAssoc_step (.var 1 : Term 3) (.var 2) (.var 0)
theorem mulAssoc_at {n : Nat} (a b c : Term n) : Derives [] (mulAssocF a b c) := by
  have h := reopen_first _ mulAssoc_closed
  change Derives [] (mulAssocF (.var 1 : Term 3) (.var 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases c (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,mulAssocF,subst,subst_binary,substTerm,mulT] using hs

theorem mulRightOne {n : Nat} (a : Term n) : Derives [] (.eq (mulT a C1) a) :=
  eq_trans_obj (mul_succ_obj a C0)
    (eq_trans_obj (binary_congr_left .add _ _ a (mul_zero_obj a)) (Derives.andL (numArith_at a)))

-- Saturation of the left factor, counterpart to D2154 cap_mul_inside.
theorem cap_mul_left {n : Nat} (C b x : Term n) :
    Derives [] (.eq (capT C (mulT (capT C x) b)) (capT C (mulT x b))) := by
  apply Derives.orE (weak0 (total_source x C))
  · have h : Derives [.le x C] (.le x C) := Derives.hyp (by simp)
    exact capValue_congr C _ _ (binary_congr_left .mul _ _ b (Derives.impE (weak0 (cap_small C x)) h))
  · let Γ : List (Form n) := [.le C x]
    have h : Derives Γ (.le C x) := Derives.hyp (by simp [Γ])
    have he := Derives.impE (weak0 (cap_large C x)) h
    apply Derives.orE (weak0 (em_obj (.eq b C0)))
    · have hz : Derives (.eq b C0::Γ) (.eq b C0) := Derives.hyp (by simp)
      have hz1 := eq_trans_obj (binary_congr_right .mul (capT C x) b C0 hz) (weak0 (mul_zero_obj _))
      have hz2 := eq_trans_obj (binary_congr_right .mul x b C0 hz) (weak0 (mul_zero_obj _))
      exact capValue_congr C _ _ (eq_trans_obj hz1 (eq_symm_object hz2))
    · let Δ : List (Form n) := .not (.eq b C0)::Γ
      have hn : Derives Δ (.not (.eq b C0)) := Derives.hyp (by simp [Δ])
      have hb := positive_of_nonzero b hn
      have h1 : Derives Δ (.le C (mulT x b)) :=
        replace_le_left (weak0 (mulRightOne C)) (mul_mono C x C1 b (wcons _ h) hb)
      have h2 : Derives Δ (.le C (mulT (capT C x) b)) :=
        replace_le_left (weak0 (mulRightOne C))
          (mul_mono C (capT C x) C1 b
            (replace_le_right (eq_symm_object (wcons _ he)) (weak0 (refl_source C))) hb)
      exact eq_trans_obj (Derives.impE (weak0 (cap_large C (mulT (capT C x) b))) h2)
        (eq_symm_object (Derives.impE (weak0 (cap_large C (mulT x b))) h1))

-- A carrier whose length is the sum of the lengths of q and nonzero p:
-- append |q| literal zero bits after p using the primitive formed smash.
-- This avoids any new recursive bound or unproved clockAdd length axiom.
def joinClock {n : Nat} (q p : Term n) : Term n := mulT (smashT q C1) p

theorem smashT_eq {n : Nat} (a b : Term n) : smashT a b = sh a b := by
  unfold smashT binary sh
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ i=>
    have he : i=0 := by apply Fin.ext; omega
    subst i; rfl

theorem smashOne_zero {n : Nat} : Derives [] (.eq (smashT (C0:Term n) C1) C1) := by
  have h : Derives [] (embedOpen (.eq (sh z one) one : OpenFormula 2)) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hs := Derives.sub (fun _=>(C0:Term n)) h
  have h' : Derives [] (.eq (smashT (C0:Term 2) C1) C1) := by
    rw [smashT_eq]; exact h
  have ht := Derives.sub (fun _=>(C0:Term n)) h'
  simpa only [List.map_nil,subst,smashT,subst_binary,subst_const_zero,subst_const_one] using ht

theorem smashOne_half {n : Nat} (q : Term n) :
    Derives [] (.imp (.not (.eq q C0))
      (.eq (smashT q C1) (mulT C2 (smashT (mspT q C1) C1)))) := by
  have h : Derives [] (embedOpen (.imp (.not (.eq x z))
    (.and (.eq (sh x one) (mul two (sh (ms x one) one))) (.eq (sh y x) (mul (sh y one) (sh y (ms x one))))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have h' : Derives [] (.imp (.not (.eq x C0))
      (.eq (smashT x C1) (mulT C2 (smashT (mspT x C1) C1)))) := by
    rw [smashT_eq,mulT_eq,smashT_eq,msT_eq]
    apply Derives.impI
    have hh : Derives [.not (.eq x C0)] (.not (.eq x C0)) := Derives.hyp (by simp)
    exact Derives.andL (Derives.impE (weak0 h) hh)
  have hs := Derives.sub (Fin.cases q (fun _=>(C0:Term n))) h'
  simpa only [List.map_nil,subst,subst_binary,subst_const_zero,subst_const_one,subst_c2,substTerm,smashT,mspT,mulT,x] using hs

theorem smashOne_congr {n : Nat} {Γ : List (Form n)} (q p : Term n)
    (he : Derives Γ (.eq q p)) : Derives Γ (.eq (smashT q C1) (smashT p C1)) :=
  binary_congr_left .smash q p C1 he

def smashPosO : OpenFormula 1 := .le C1 (smashT (.var 0) C1)
theorem smashPos_half {n : Nat} (q : Term n) :
    Derives [] (.imp (.le C1 (smashT (mspT q C1) C1)) (.le C1 (smashT q C1))) := by
  apply Derives.impI
  let p := mspT q C1
  let Γ : List (Form n) := [.le C1 (smashT p C1)]
  have ih : Derives Γ (.le C1 (smashT p C1)) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have hs := eq_trans_obj (smashOne_congr q C0 he) (weak0 smashOne_zero)
    exact replace_le_right (eq_symm_object hs) (weak0 (refl_source C1))
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have he := Derives.impE (weak0 (smashOne_half q)) hn
    have h12 : Derives Δ (.le C1 C2) := mono_apply C1 C1 (weak0 (refl_source C1))
    have hm := mul_mono C1 C2 C1 (smashT p C1) h12 (wcons _ ih)
    have h1 := replace_le_left (weak0 (mulRightOne C1) : Derives Δ (.eq (mulT C1 C1) C1)) hm
    exact replace_le_right (eq_symm_object he) h1
theorem smashPos_paid : Derives [] (.all (embedOpen smashPosO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction smashPosO)) ?_) ?_
  · simpa only [pindBase,smashPosO,embedOpen,instanceOf,subst,subst_binary,smashT,subst_const_one,substTerm,plug]
      using (replace_le_right (eq_symm_object (smashOne_zero : Derives [] (.eq (smashT (C0:Term 0) C1) C1))) (refl_source C1))
  · apply Derives.allI
    simpa only [pindParent,smashPosO,embedOpen,subst,subst_binary,smashT,subst_const_one,substTerm,msT_eq] using smashPos_half (.var 0 : Term 1)
theorem smashPos_at {n : Nat} (q : Term n) : Derives [] (.le C1 (smashT q C1)) := by
  have h := reopen_first _ smashPos_paid
  change Derives [] (.le C1 (smashT (.var 0 : Term 1) C1)) at h
  have hs := Derives.sub (fun _=>q) h
  simpa only [List.map_nil,subst,subst_binary,subst_const_one,substTerm,smashT] using hs

theorem join_base {n : Nat} (p : Term n) : Derives [] (.eq (joinClock C0 p) p) :=
  eq_trans_obj (binary_congr_left .mul _ _ p smashOne_zero) (Derives.andR (Derives.andR (numArith_at p)))

theorem join_congr {n : Nat} {Γ : List (Form n)} (q r p : Term n) (he : Derives Γ (.eq q r)) :
    Derives Γ (.eq (joinClock q p) (joinClock r p)) :=
  binary_congr_left .mul _ _ p (smashOne_congr q r he)

theorem join_even {n : Nat} (q p : Term n) :
    Derives [] (.imp (.not (.eq q C0)) (.eq (joinClock q p) (mulT C2 (joinClock (mspT q C1) p)))) := by
  apply Derives.impI
  have h : Derives [.not (.eq q C0)] (.not (.eq q C0)) := Derives.hyp (by simp)
  have he := Derives.impE (weak0 (smashOne_half q)) h
  exact eq_trans_obj (binary_congr_left .mul _ _ p he) (weak0 (mulAssoc_at C2 (smashT (mspT q C1) C1) p))

theorem join_positive {n : Nat} {Γ : List (Form n)} (q p : Term n)
    (hp : Derives Γ (.not (.eq p C0))) : Derives Γ (.not (.eq (joinClock q p) C0)) := by
  have h := mul_mono C1 (smashT q C1) C1 p (weak0 (smashPos_at q)) (positive_of_nonzero p hp)
  have h' := replace_le_left (weak0 (mulRightOne C1)) h
  apply Derives.notI
  have he : Derives (.eq (joinClock q p) C0::Γ) (.eq (joinClock q p) C0) := Derives.hyp (by simp)
  exact Derives.notE (succ_not_le_self (C0:Term n)) (replace_le_right he (wcons _ h'))

def joinLenF {n : Nat} (q p : Term n) : Form n :=
  .imp (.not (.eq p C0)) (.eq (lenT (joinClock q p)) (addT (lenT p) (lenT q)))

theorem joinLen_base {n : Nat} (p : Term n) : Derives [] (joinLenF C0 p) := by
  apply Derives.impI
  have h1 := unary_congr_obj .len _ _ (weak0 (join_base p) : Derives [.not (.eq p C0)] (.eq (joinClock C0 p) p))
  have h2 := eq_symm_object (weak0 (add_zero_obj (lenT p)) : Derives [.not (.eq p C0)] (.eq (addT (lenT p) C0) (lenT p)))
  have h3 := binary_congr_right .add (lenT p) _ _ (eq_symm_object (weak0 len_zero_obj : Derives [.not (.eq p C0)] (.eq (lenT C0) C0)))
  exact eq_trans_obj h1 (eq_trans_obj h2 h3)

theorem joinLen_half {n : Nat} (q p : Term n) :
    Derives [] (.imp (joinLenF (mspT q C1) p) (joinLenF q p)) := by
  apply Derives.impI; apply Derives.impI
  let r := mspT q C1
  let Γ : List (Form n) := [.not (.eq p C0),joinLenF r p]
  have h : Derives Γ (.not (.eq p C0)) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (joinLenF r p) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have h1 := unary_congr_obj .len _ _ (join_congr q C0 p he)
    have h2 : Derives (.eq q C0::Γ) (.eq (lenT (joinClock C0 p)) (addT (lenT p) (lenT C0))) :=
      Derives.impE (weak0 (joinLen_base p)) (wcons _ h)
    have h3 := binary_congr_right .add (lenT p) _ _ (eq_symm_object (unary_congr_obj .len _ _ he))
    exact eq_trans_obj h1 (eq_trans_obj h2 h3)
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have he := Derives.impE (weak0 (join_even q p)) hn
    have hm := digit_half_at false (joinClock q p) (joinClock r p) he
    have hj := join_positive q p (wcons _ h : Derives Δ (.not (.eq p C0)))
    have hl := Derives.impE (weak0 (len_half_obj (joinClock q p))) hj
    have h1 := eq_trans_obj hl (unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ hm))
    have hi : Derives Δ (.eq (lenT (joinClock r p)) (addT (lenT p) (lenT r))) :=
      Derives.impE (wcons _ ih) (wcons _ h)
    have h2 := unary_congr_obj .succ _ _ hi
    have h3 := eq_symm_object (weak0 (add_succ_obj (lenT p) (lenT r)) : Derives Δ _)
    have h4 := binary_congr_right .add (lenT p) _ _ (eq_symm_object (Derives.impE (weak0 (len_half_obj q)) hn))
    exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 h4))

def joinLenO : OpenFormula 2 := .imp (.not (.eq (.var 1) C0))
  (.eq (lenT (joinClock (.var 0) (.var 1))) (addT (lenT (.var 1)) (lenT (.var 0))))
theorem join_sub {n m : Nat} (s : Sub n m) (q p : Term n) :
    substTerm s (joinClock q p)=joinClock (substTerm s q) (substTerm s p) := by
  simp only [joinClock,mulT,smashT,subst_binary,subst_const_one]
theorem joinLen_sub {n m : Nat} (s : Sub n m) (q p : Term n) :
    subst s (joinLenF q p)=joinLenF (substTerm s q) (substTerm s p) := by
  simp only [joinLenF,subst,join_sub,subst_const_zero,subst_lenT,addT,subst_binary]
theorem joinLen_paid : Derives [] (.all (embedOpen joinLenO)) := by
  have hE : embedOpen joinLenO = joinLenF (.var 0 : Term 2) (.var 1) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction joinLenO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,joinLen_sub]; exact joinLen_base _
  · apply Derives.allI
    unfold pindParent; rw [hE,joinLen_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using joinLen_half (.var 0 : Term 2) (.var 1)
theorem archived_joinLen : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen joinLenO))) :=
  exact_archived_transfer _ joinLen_paid

-- Actual cap exponent addition using a positive existing physical carrier.
-- Compare the unchanged capped recursion at the joined carrier, not a
-- mathematical power or a generic exponent operator.
def cappedJoinF {n : Nat} (q p b B : Term n) : Form n :=
  .imp (.and (.le C1 B) (.not (.eq p C0)))
    (.eq (cappedT (joinClock q p) b B) (capT B (mulT (cappedT q b B) (cappedT p b B))))

theorem cappedJoin_base {n : Nat} (p b B : Term n) : Derives [] (cappedJoinF C0 p b B) := by
  apply Derives.impI
  let H : Form n := .and (.le C1 B) (.not (.eq p C0))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hq := Derives.impE (weak0 (capped_zero b B)) (Derives.andL h)
  have h1 := capped_congr _ _ b B (weak0 (join_base p) : Derives [H] _)
  have h2 := binary_congr_left .mul _ _ (cappedT p b B) hq
  have h3 : Derives [H] (.eq (mulT C1 (cappedT p b B)) (cappedT p b B)) :=
    Derives.andR (Derives.andR (weak0 (numArith_at (cappedT p b B))))
  have h4 := Derives.impE (weak0 (cap_small B (cappedT p b B))) (weak0 (capped_bound p b B) : Derives [H] _)
  exact eq_trans_obj h1 (eq_symm_object (eq_trans_obj (capValue_congr B _ _ (eq_trans_obj h2 h3)) h4))

theorem cappedJoin_half {n : Nat} (q p b B : Term n) :
    Derives [] (.imp (cappedJoinF (mspT q C1) p b B) (cappedJoinF q p b B)) := by
  apply Derives.impI; apply Derives.impI
  let r := mspT q C1
  let H : Form n := .and (.le C1 B) (.not (.eq p C0))
  let Γ : List (Form n) := [H,cappedJoinF r p b B]
  have h : Derives Γ H := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (cappedJoinF r p b B) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    have h1 := capped_congr _ _ b B (join_congr q C0 p he)
    have h2 : Derives (.eq q C0::Γ) (.eq (cappedT (joinClock C0 p) b B)
          (capT B (mulT (cappedT C0 b B) (cappedT p b B)))) :=
      Derives.impE (weak0 (cappedJoin_base p b B)) (wcons _ h)
    have h3 := capValue_congr B _ _ (binary_congr_left .mul _ _ (cappedT p b B)
      (eq_symm_object (capped_congr q C0 b B he)))
    exact eq_trans_obj h1 (eq_trans_obj h2 h3)
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hj := join_positive q p (wcons _ (Derives.andR h) : Derives Δ _)
    have he := Derives.impE (weak0 (join_even q p)) hn
    have hm := digit_half_at false (joinClock q p) (joinClock r p) he
    have hc := Derives.impE (weak0 (capped_half (joinClock q p) b B)) hj
    have hx : Derives Δ (.eq (cappedT (joinClock r p) b B)
      (capT B (mulT (cappedT r b B) (cappedT p b B)))) :=
      Derives.impE (wcons _ ih) (wcons _ h)
    let x := cappedT r b B
    let y := cappedT p b B
    have h1 := capValue_congr B _ _ (binary_congr_right .mul b _ _ (capped_congr _ _ b B hm))
    have h2 := capValue_congr B _ _ (binary_congr_right .mul b _ _ hx)
    have h3 : Derives Δ (.eq (capT B (mulT b (capT B (mulT x y)))) (capT B (mulT b (mulT x y)))) :=
      weak0 (cap_mul_inside B b (mulT x y))
    have h4 := capValue_congr B _ _ (eq_symm_object (weak0 (mulAssoc_at b x y) : Derives Δ (mulAssocF b x y)))
    have h5 : Derives Δ (.eq (capT B (mulT (mulT b x) y)) (capT B (mulT (capT B (mulT b x)) y))) :=
      eq_symm_object (weak0 (cap_mul_left B y (mulT b x)))
    have h6 := capValue_congr B _ _ (binary_congr_left .mul _ _ y
      (eq_symm_object (Derives.impE (weak0 (capped_half q b B)) hn)))
    exact eq_trans_obj hc (eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3
      (eq_trans_obj h4 (eq_trans_obj h5 h6)))))

def cappedJoinO : OpenFormula 4 :=
  .imp (.and (.le C1 (.var 3)) (.not (.eq (.var 1) C0)))
    (.eq (cappedT (joinClock (.var 0) (.var 1)) (.var 2) (.var 3))
      (capT (.var 3) (mulT (cappedT (.var 0) (.var 2) (.var 3)) (cappedT (.var 1) (.var 2) (.var 3)))))
theorem cappedJoin_sub {n m : Nat} (s : Sub n m) (q p b B : Term n) :
    subst s (cappedJoinF q p b B) = cappedJoinF (substTerm s q) (substTerm s p) (substTerm s b) (substTerm s B) := by
  simp only [cappedJoinF,cappedT,subst,cap_sub,join_sub,subst_ternary,subst_binary,mulT,subst_const_one,subst_const_zero]
theorem cappedJoin_paid : Derives [] (.all (embedOpen cappedJoinO)) := by
  have hE : embedOpen cappedJoinO = cappedJoinF (.var 0 : Term 4) (.var 1) (.var 2) (.var 3) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction cappedJoinO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,cappedJoin_sub]; exact cappedJoin_base _ _ _
  · apply Derives.allI
    unfold pindParent; rw [hE,cappedJoin_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using cappedJoin_half (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)
theorem cappedJoin_at {n : Nat} (q p b B : Term n) : Derives [] (cappedJoinF q p b B) := by
  have h := reopen_first _ cappedJoin_paid
  change Derives [] (cappedJoinF (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)) at h
  have hs := Derives.sub (Fin.cases q (Fin.cases p (Fin.cases b (fun _=>B)))) h
  rw [cappedJoin_sub] at hs; exact hs
theorem archived_cappedJoin : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen cappedJoinO))) :=
  exact_archived_transfer _ cappedJoin_paid

-- From a lower bound at a large paid ceiling, recover exact attainment at
-- the desired elapsed cap. This is the final native numeric clock interface.
theorem attainFromLower {n : Nat} {Γ : List (Form n)} (q a S B : Term n)
    (hS : Derives Γ (.le C1 S)) (hSB : Derives Γ (.le S B))
    (hL : Derives Γ (.le S (cappedT q a B))) :
    Derives Γ (.eq (cappedT q a S) S) := by
  have hn := Derives.impE (weak0 (cappedNested_at q a S B)) (Derives.andI hS hSB)
  exact eq_trans_obj (eq_symm_object hn) (Derives.impE (weak0 (cap_large S (cappedT q a B))) hL)

-- Explicit paid extra carrier r increases the internally represented degree
-- by |r|. No new external fixed exponent is assumed.
def slackTransferF {n : Nat} (r q b T a S B : Term n) : Form n :=
  .imp (.and (.eq (cappedT q b T) T)
    (.and (.not (.eq q C0))
      (.and (.le C1 T) (.and (.le T B)
        (.and (.le C1 S) (.and (.le S B)
          (.and (.le b a) (.and (.le C2 a) (.le S (mulT (capT B (succT (lenT r))) T))))))))))
    (.eq (cappedT (joinClock r q) a S) S)

theorem slackTransfer_source {n : Nat} (r q b T a S B : Term n) :
    Derives [] (slackTransferF r q b T a S B) := by
  apply Derives.impI
  let H : Form n := .and (.eq (cappedT q b T) T)
    (.and (.not (.eq q C0))
      (.and (.le C1 T) (.and (.le T B)
        (.and (.le C1 S) (.and (.le S B)
          (.and (.le b a) (.and (.le C2 a) (.le S (mulT (capT B (succT (lenT r))) T)))))))))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hq := Derives.andL (Derives.andR h)
  have hT := Derives.andL (Derives.andR (Derives.andR h))
  have hTB := Derives.andL (Derives.andR (Derives.andR (Derives.andR h)))
  have hS := Derives.andL (Derives.andR (Derives.andR (Derives.andR (Derives.andR h))))
  have hSB := Derives.andL (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR h)))))
  have hba := Derives.andL (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR h))))))
  have ha := Derives.andL (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR h)))))))
  have hpaid := Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR (Derives.andR h)))))))
  have hB := le_trans _ _ _ hT hTB
  have ht : Derives [H] (.le T (cappedT q a B)) :=
    Derives.impE (weak0 (capAttainedLower_source q b T a B))
      (Derives.andI (Derives.andL h) (Derives.andI hT (Derives.andI hTB hba)))
  have hr := Derives.impE (weak0 (capGrow_at r a B)) (Derives.andI hB ha)
  have hm := mul_mono _ _ _ _ hr ht
  have hL := cap_lower B (mulT (cappedT r a B) (cappedT q a B)) S hSB (le_trans _ _ _ hpaid hm)
  have he := Derives.impE (weak0 (cappedJoin_at r q a B)) (Derives.andI hB hq)
  exact attainFromLower (joinClock r q) a S B hS hSB (replace_le_right (eq_symm_object he) hL)

theorem archived_slackTransfer : Archived.PrintedProvable (Archived.closeAll
    (slackTransferF (.var 0 : Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  exact_archived_transfer _ (slackTransfer_source _ _ _ _ _ _ _)

-- Two independent old paid clocks, one for source preprocessing and the
-- other for target execution. Positive joined carrier p is the old source
-- degree; r may be any existing target degree.
def productTransferF {n : Nat} (r q b T c P a S B : Term n) : Form n :=
  .imp (.and (.eq (cappedT r b T) T)
    (.and (.eq (cappedT q c P) P)
      (.and (.not (.eq q C0))
        (.and (.le C1 T) (.and (.le T B)
          (.and (.le C1 P) (.and (.le P B)
            (.and (.le C1 S) (.and (.le S B)
              (.and (.le b a) (.and (.le c a) (.le S (mulT T P)))))))))))))
    (.eq (cappedT (joinClock r q) a S) S)

theorem productTransfer_source {n : Nat} (r q b T c P a S B : Term n) :
    Derives [] (productTransferF r q b T c P a S B) := by
  apply Derives.impI
  let H : Form n := .and (.eq (cappedT r b T) T)
    (.and (.eq (cappedT q c P) P)
      (.and (.not (.eq q C0))
        (.and (.le C1 T) (.and (.le T B)
          (.and (.le C1 P) (.and (.le P B)
            (.and (.le C1 S) (.and (.le S B)
              (.and (.le b a) (.and (.le c a) (.le S (mulT T P))))))))))))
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
  have hB := le_trans _ _ _ (Derives.andL h2) (Derives.andL h3)
  have ht : Derives [H] (.le T (cappedT r a B)) :=
    Derives.impE (weak0 (capAttainedLower_source r b T a B))
      (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL h2) (Derives.andI (Derives.andL h3) (Derives.andL h8))))
  have hp : Derives [H] (.le P (cappedT q a B)) :=
    Derives.impE (weak0 (capAttainedLower_source q c P a B))
      (Derives.andI (Derives.andL h0) (Derives.andI (Derives.andL h4) (Derives.andI (Derives.andL h5) (Derives.andL h9))))
  have hm := mul_mono _ _ _ _ ht hp
  have hL := cap_lower B (mulT (cappedT r a B) (cappedT q a B)) S (Derives.andL h7)
    (le_trans _ _ _ (Derives.andR h9) hm)
  have he := Derives.impE (weak0 (cappedJoin_at r q a B)) (Derives.andI hB (Derives.andL h1))
  exact attainFromLower (joinClock r q) a S B (Derives.andL h6) (Derives.andL h7)
    (replace_le_right (eq_symm_object he) hL)

theorem archived_productTransfer : Archived.PrintedProvable (Archived.closeAll
    (productTransferF (.var 0 : Term 9) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))) :=
  exact_archived_transfer _ (productTransfer_source _ _ _ _ _ _ _ _ _)

-- Capped addition compatibility, needed for the measured wrapper's sum
-- of source rows, target rows, host input and code-budget lengths.
theorem cap_add_inside {n : Nat} (B x y : Term n) :
    Derives [] (.eq (capT B (addT (capT B x) (capT B y))) (capT B (addT x y))) := by
  apply Derives.orE (weak0 (total_source x B))
  · let Γ : List (Form n) := [.le x B]
    have hx : Derives Γ (.le x B) := Derives.hyp (by simp [Γ])
    have ex := Derives.impE (weak0 (cap_small B x)) hx
    apply Derives.orE (weak0 (total_source y B))
    · have hy : Derives (.le y B::Γ) (.le y B) := Derives.hyp (by simp)
      have ey := Derives.impE (weak0 (cap_small B y)) hy
      exact capValue_congr B _ _ (eq_trans_obj (binary_congr_left .add _ _ (capT B y) (wcons _ ex))
        (binary_congr_right .add x _ _ ey))
    · let Δ := .le B y::Γ
      have hy : Derives Δ (.le B y) := Derives.hyp (by simp [Δ])
      have ey := Derives.impE (weak0 (cap_large B y)) hy
      have ha : Derives Δ (.le B (addT x y)) :=
        le_trans _ _ _ hy (Derives.andR (weak0 (addBounds_source x y)))
      have hb : Derives Δ (.le B (addT (capT B x) (capT B y))) :=
        replace_le_left ey (Derives.andR (weak0 (addBounds_source (capT B x) (capT B y))))
      exact eq_trans_obj (Derives.impE (weak0 (cap_large B _)) hb)
        (eq_symm_object (Derives.impE (weak0 (cap_large B _)) ha))
  · let Γ : List (Form n) := [.le B x]
    have hx : Derives Γ (.le B x) := Derives.hyp (by simp [Γ])
    have ex := Derives.impE (weak0 (cap_large B x)) hx
    have ha : Derives Γ (.le B (addT x y)) := le_trans _ _ _ hx (Derives.andL (weak0 (addBounds_source x y)))
    have hb : Derives Γ (.le B (addT (capT B x) (capT B y))) :=
      replace_le_left ex (Derives.andL (weak0 (addBounds_source (capT B x) (capT B y))))
    exact eq_trans_obj (Derives.impE (weak0 (cap_large B _)) hb)
      (eq_symm_object (Derives.impE (weak0 (cap_large B _)) ha))

theorem capAdd_bound {n : Nat} {Γ : List (Form n)} (B x y U V : Term n)
    (hx : Derives Γ (.le (capT B x) U)) (hy : Derives Γ (.le (capT B y) V)) :
    Derives Γ (.le (capT B (addT x y)) (capT B (addT U V))) :=
  replace_le_left (weak0 (cap_add_inside B x y))
    (Derives.impE (weak0 (cap_mono B B (addT (capT B x) (capT B y)) (addT U V)))
      (Derives.andI (weak0 (refl_source B)) (add_mono _ _ _ _ hx hy)))

theorem mulRightTwo {n : Nat} (x : Term n) :
    Derives [] (.eq (mulT x C2) (addT x x)) :=
  eq_trans_obj (mul_succ_obj x C1) (binary_congr_left .add _ _ x (mulRightOne x))

-- Given separate capped lower bounds for two paid quantities at one clock,
-- one additional positive carrier with at least a factor two doubles that
-- common bound. This is an exact sum-growth object theorem.
def sumGrowF {n : Nat} (r q a B x y : Term n) : Form n :=
  .imp (.and (.le C1 B) (.and (.le C2 a)
    (.and (.not (.eq q C0)) (.and (.not (.eq r C0))
      (.and (.le (capT B x) (cappedT q a B)) (.le (capT B y) (cappedT q a B)))))))
    (.le (capT B (addT x y)) (cappedT (joinClock q r) a B))

theorem sumGrow_source {n : Nat} (r q a B x y : Term n) :
    Derives [] (sumGrowF r q a B x y) := by
  apply Derives.impI
  let H : Form n := .and (.le C1 B) (.and (.le C2 a)
    (.and (.not (.eq q C0)) (.and (.not (.eq r C0))
      (.and (.le (capT B x) (cappedT q a B)) (.le (capT B y) (cappedT q a B))))))
  have h : Derives [H] H := Derives.hyp (by simp)
  have h0 := Derives.andR h
  have h1 := Derives.andR h0
  have h2 := Derives.andR h1
  have h3 := Derives.andR h2
  let v := cappedT q a B
  let s := cappedT r a B
  have hB := Derives.andL h
  have ha := Derives.andL h0
  have hq := Derives.andL h1
  have hr := Derives.andL h2
  have hlen : Derives [H] (.not (.eq (lenT r) C0)) := by
    apply Derives.notI
    exact Derives.notE (wcons _ hr) (len_zero_back r (Derives.hyp (by simp)))
  have hL := positive_of_nonzero (lenT r) hlen
  have h2R := Derives.impE (Derives.andR (weak0 (shift_source C1 (lenT r)))) hL
  have hS := Derives.impE (weak0 (capGrow_at r a B)) (Derives.andI hB ha)
  have hS' : Derives [H] (.le (capT B C2) s) :=
    le_trans _ _ _ (Derives.impE (weak0 (cap_mono B B C2 (succT (lenT r))))
      (Derives.andI (weak0 (refl_source B)) h2R)) hS
  have hsum := capAdd_bound B x y v v (Derives.andL h3) (Derives.andR h3)
  have hsum' := replace_le_right (eq_symm_object (capValue_congr B _ _ (weak0 (mulRightTwo v) : Derives [H] _))) hsum
  have hclip : Derives [H] (.eq (capT B (mulT v (capT B C2))) (capT B (mulT v C2))) :=
    weak0 (cap_mul_inside B v C2)
  have hm := mul_mono v v (capT B C2) s (weak0 (refl_source v)) hS'
  have hM := Derives.impE (weak0 (cap_mono B B (mulT v (capT B C2)) (mulT v s)))
    (Derives.andI (weak0 (refl_source B)) hm)
  -- Join order chosen so the product is v*s, with positive old r.
  have hj := Derives.impE (weak0 (cappedJoin_at q r a B)) (Derives.andI hB hr)
  have hR := le_trans _ _ _ hsum' (replace_le_left hclip hM)
  exact replace_le_right (eq_symm_object hj) hR

def fourSumGrowF {n : Nat} (r s q a B x y z w : Term n) : Form n :=
  .imp (.and (.le C1 B) (.and (.le C2 a)
    (.and (.not (.eq q C0)) (.and (.not (.eq r C0)) (.and (.not (.eq s C0))
      (.and (.le (capT B x) (cappedT q a B)) (.and (.le (capT B y) (cappedT q a B))
        (.and (.le (capT B z) (cappedT q a B)) (.le (capT B w) (cappedT q a B))))))))))
    (.le (capT B (addT (addT x y) (addT z w))) (cappedT (joinClock (joinClock q r) s) a B))

theorem fourSumGrow_source {n : Nat} (r s q a B x y z w : Term n) :
    Derives [] (fourSumGrowF r s q a B x y z w) := by
  apply Derives.impI
  let H : Form n := .and (.le C1 B) (.and (.le C2 a)
    (.and (.not (.eq q C0)) (.and (.not (.eq r C0)) (.and (.not (.eq s C0))
      (.and (.le (capT B x) (cappedT q a B)) (.and (.le (capT B y) (cappedT q a B))
        (.and (.le (capT B z) (cappedT q a B)) (.le (capT B w) (cappedT q a B)))))))))
  have h : Derives [H] H := Derives.hyp (by simp)
  have h0 := Derives.andR h
  have h1 := Derives.andR h0
  have h2 := Derives.andR h1
  have h3 := Derives.andR h2
  have h4 := Derives.andR h3
  have h5 := Derives.andR h4
  have h6 := Derives.andR h5
  have hxy := Derives.impE (weak0 (sumGrow_source r q a B x y))
    (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL h0)
      (Derives.andI (Derives.andL h1) (Derives.andI (Derives.andL h2)
        (Derives.andI (Derives.andL h4) (Derives.andL h5))))))
  have hzw := Derives.impE (weak0 (sumGrow_source r q a B z w))
    (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL h0)
      (Derives.andI (Derives.andL h1) (Derives.andI (Derives.andL h2)
        (Derives.andI (Derives.andL h6) (Derives.andR h6))))))
  have hq := join_positive q r (Derives.andL h2)
  exact Derives.impE (weak0 (sumGrow_source s (joinClock q r) a B (addT x y) (addT z w)))
    (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL h0)
      (Derives.andI hq (Derives.andI (Derives.andL h3) (Derives.andI hxy hzw)))))

theorem archived_sumGrow : Archived.PrintedProvable (Archived.closeAll
    (sumGrowF (.var 0 : Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) :=
  exact_archived_transfer _ (sumGrow_source _ _ _ _ _ _)
theorem archived_fourSumGrow : Archived.PrintedProvable (Archived.closeAll
    (fourSumGrowF (.var 0 : Term 9) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))) :=
  exact_archived_transfer _ (fourSumGrow_source _ _ _ _ _ _ _ _ _)

-- The overhead exponent k is a FIXED compiler constant (meta Nat). Each
-- instance expands only k literal formed joins/products. The input degree
-- q remains arbitrary/internal, and each resulting source derivation is finite.
def repeatClock {n : Nat} : Nat → Term n → Term n
  | 0,_=>C0
  | k+1,q=>joinClock (repeatClock k q) q

def boundedPow {n : Nat} (B x : Term n) : Nat → Term n
  | 0=>C1
  | k+1=>capT B (mulT (boundedPow B x k) x)

def fixedLenMul {n : Nat} : Nat → Term n → Term n
  | 0,_=>C0
  | k+1,t=>addT t (fixedLenMul k t)

theorem repeatLen_source {n : Nat} (k : Nat) (q : Term n) :
    Derives [] (.imp (.not (.eq q C0)) (.eq (lenT (repeatClock k q)) (fixedLenMul k (lenT q)))) := by
  induction k with
  | zero=> apply Derives.impI; exact weak0 len_zero_obj
  | succ k ih=>
    apply Derives.impI
    let H : Form n := .not (.eq q C0)
    have h : Derives [H] H := Derives.hyp (by simp)
    have hJ := reopen_first _ joinLen_paid
    change Derives [] (joinLenF (.var 0 : Term 2) (.var 1)) at hJ
    have hs := Derives.sub (Fin.cases (repeatClock k q) (fun _=>q)) hJ
    rw [joinLen_sub] at hs
    have he : Derives [] (joinLenF (repeatClock k q) q) := hs
    have h1 := Derives.impE (weak0 he) h
    have h2 := binary_congr_right .add (lenT q) _ _ (Derives.impE (weak0 ih) h)
    exact eq_trans_obj h1 h2

def repeatBoundF {n : Nat} (k : Nat) (q a B x : Term n) : Form n :=
  .imp (.and (.le C1 B) (.and (.not (.eq q C0)) (.le (capT B x) (cappedT q a B))))
    (.le (boundedPow B x k) (cappedT (repeatClock k q) a B))

theorem repeatBound_source {n : Nat} (k : Nat) (q a B x : Term n) :
    Derives [] (repeatBoundF k q a B x) := by
  induction k with
  | zero=>
    apply Derives.impI
    let H : Form n := .and (.le C1 B) (.and (.not (.eq q C0)) (.le (capT B x) (cappedT q a B)))
    have h : Derives [H] H := Derives.hyp (by simp)
    exact replace_le_right (eq_symm_object (Derives.impE (weak0 (capped_zero a B)) (Derives.andL h)))
      (weak0 (refl_source C1))
  | succ k ih=>
    apply Derives.impI
    let H : Form n := .and (.le C1 B) (.and (.not (.eq q C0)) (.le (capT B x) (cappedT q a B)))
    have h : Derives [H] H := Derives.hyp (by simp)
    have hP := Derives.impE (weak0 ih) h
    have hm := mul_mono _ _ _ _ hP (Derives.andR (Derives.andR h))
    have hc := Derives.impE (weak0 (cap_mono B B (mulT (boundedPow B x k) (capT B x))
      (mulT (cappedT (repeatClock k q) a B) (cappedT q a B))))
      (Derives.andI (weak0 (refl_source B)) hm)
    have hx : Derives [H] (.eq (capT B (mulT (boundedPow B x k) (capT B x)))
       (capT B (mulT (boundedPow B x k) x))) := weak0 (cap_mul_inside B (boundedPow B x k) x)
    have hj := Derives.impE (weak0 (cappedJoin_at (repeatClock k q) q a B))
      (Derives.andI (Derives.andL h) (Derives.andL (Derives.andR h)))
    exact replace_le_right (eq_symm_object hj) (replace_le_left hx hc)

def fixedOverheadF {n : Nat} (k : Nat) (q u a B x m S : Term n) : Form n :=
  .imp (.and (.le C1 B)
    (.and (.not (.eq q C0)) (.and (.not (.eq u C0))
      (.and (.le (capT B x) (cappedT q a B))
        (.and (.le (capT B m) (cappedT u a B))
          (.and (.le C1 S) (.and (.le S B)
            (.le S (capT B (mulT (boundedPow B x k) m))))))))))
    (.eq (cappedT (joinClock (repeatClock k q) u) a S) S)

theorem fixedOverhead_source {n : Nat} (k : Nat) (q u a B x m S : Term n) :
    Derives [] (fixedOverheadF k q u a B x m S) := by
  apply Derives.impI
  let H : Form n := .and (.le C1 B)
    (.and (.not (.eq q C0)) (.and (.not (.eq u C0))
      (.and (.le (capT B x) (cappedT q a B))
        (.and (.le (capT B m) (cappedT u a B))
          (.and (.le C1 S) (.and (.le S B)
            (.le S (capT B (mulT (boundedPow B x k) m)))))))))
  have h : Derives [H] H := Derives.hyp (by simp)
  have h0 := Derives.andR h
  have h1 := Derives.andR h0
  have h2 := Derives.andR h1
  have h3 := Derives.andR h2
  have h4 := Derives.andR h3
  have h5 := Derives.andR h4
  have hx := Derives.impE (weak0 (repeatBound_source k q a B x))
    (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL h0) (Derives.andL h2)))
  have hm := mul_mono _ _ _ _ hx (Derives.andL h3)
  have hc := Derives.impE (weak0 (cap_mono B B (mulT (boundedPow B x k) (capT B m))
      (mulT (cappedT (repeatClock k q) a B) (cappedT u a B))))
    (Derives.andI (weak0 (refl_source B)) hm)
  have hcap : Derives [H] (.eq (capT B (mulT (boundedPow B x k) (capT B m)))
      (capT B (mulT (boundedPow B x k) m))) := weak0 (cap_mul_inside B (boundedPow B x k) m)
  have hL := le_trans _ _ _ (Derives.andR h5) (replace_le_left hcap hc)
  have hj := Derives.impE (weak0 (cappedJoin_at (repeatClock k q) u a B))
    (Derives.andI (Derives.andL h) (Derives.andL h1))
  exact attainFromLower (joinClock (repeatClock k q) u) a S B (Derives.andL h4) (Derives.andL h5)
    (replace_le_right (eq_symm_object hj) hL)

theorem archived_fixedOverhead (k : Nat) : Archived.PrintedProvable (Archived.closeAll
    (fixedOverheadF k (.var 0 : Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  exact_archived_transfer _ (fixedOverhead_source k _ _ _ _ _ _ _)

#print axioms doubleGrow_closed
#print axioms factor_growth
#print axioms capGrow_half
#print axioms capGrow_paid
#print axioms archived_capGrow
#print axioms addAssoc_closed
#print axioms distrib_closed
#print axioms mulAssoc_closed
#print axioms mulRightOne
#print axioms cap_mul_left
#print axioms smashOne_zero
#print axioms smashOne_half
#print axioms smashPos_paid
#print axioms join_base
#print axioms join_even
#print axioms join_positive
#print axioms joinLen_paid
#print axioms archived_joinLen
#print axioms cappedJoin_half
#print axioms cappedJoin_paid
#print axioms archived_cappedJoin
#print axioms attainFromLower
#print axioms slackTransfer_source
#print axioms archived_slackTransfer
#print axioms productTransfer_source
#print axioms archived_productTransfer
#print axioms cap_add_inside
#print axioms capAdd_bound
#print axioms sumGrow_source
#print axioms fourSumGrow_source
#print axioms archived_fourSumGrow
#print axioms repeatLen_source
#print axioms repeatBound_source
#print axioms fixedOverhead_source
#print axioms archived_fixedOverhead
end
end D2162
