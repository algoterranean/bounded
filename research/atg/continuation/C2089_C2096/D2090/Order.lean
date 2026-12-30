namespace D2090
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082
noncomputable section
set_option maxHeartbeats 4000000

theorem cases_one_obj {α : Type} (a : α) (b : Fin 1 → α) : Fin.cases a b (1 : Fin 2) = b 0 := rfl

theorem weak0 {n : Nat} {Γ : List (Form n)} {p : Form n} (h : Derives [] p) : Derives Γ p :=
  Derives.weak (by simp) h

theorem succ_le_lower {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.le (succT a) b)) : Derives Γ (.le a b) :=
  Derives.andL (Derives.impE (Derives.andL (weak0 (succ_order_obj a b))) h)

theorem succ_le_neq {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.le (succT a) b)) : Derives Γ (.not (.eq a b)) :=
  Derives.andR (Derives.impE (Derives.andL (weak0 (succ_order_obj a b))) h)

theorem succ_le_intro {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.le a b)) (hn : Derives Γ (.not (.eq a b))) :
    Derives Γ (.le (succT a) b) :=
  Derives.impE (Derives.andR (weak0 (succ_order_obj a b))) (Derives.andI h hn)

theorem succ_not_le_self {n : Nat} {Γ : List (Form n)} (a : Term n) :
    Derives Γ (.not (.le (succT a) a)) := by
  apply Derives.notI
  exact Derives.notE (succ_le_neq a a (Derives.hyp (by simp))) (Derives.eqRefl a)

def monoF {n : Nat} (a b : Term n) : Form n := .imp (.le a b) (.le a (succT b))
def monoO : OpenFormula 2 := .imp (.le (.var 0) (.var 1)) (.le (.var 0) (succT (.var 1)))

theorem monoO_base : BaseOpen monoO := by
  exact BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.le (BaseTerm.var _) (BaseTerm.succ _ (fun _=>BaseTerm.var _)))

theorem mono_base {n : Nat} (b : Term n) : Derives [] (monoF C0 b) := by
  apply Derives.impI; exact weak0 (zero_le_term _)

theorem mono_step {n : Nat} (a b : Term n) : Derives [] (.imp (monoF a b) (monoF (succT a) b)) := by
  apply Derives.impI; apply Derives.impI
  have h : Derives [.le (succT a) b, monoF a b] (.le (succT a) b) := Derives.hyp (by simp)
  have hI : Derives [.le (succT a) b, monoF a b] (monoF a b) := Derives.hyp (by simp)
  have hlow := succ_le_lower a b h
  have hmono := Derives.impE hI hlow
  apply succ_le_intro a _
  · exact hmono
  · apply Derives.notI
    have he : Derives [.eq a (succT b), .le (succT a) b, monoF a b] (.eq a (succT b)) := Derives.hyp (by simp)
    have h' : Derives [.eq a (succT b), .le (succT a) b, monoF a b] (.le a b) := Derives.weak (by simp) hlow
    exact Derives.notE (succ_not_le_self b) (replace_le_left he h')

theorem mono_closed : Derives [] (.all (embedOpen monoO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction monoO monoO_base)) ?_) ?_
  · simpa only [pindBase,monoO,monoF,embedOpen,instanceOf,subst,subst_succT,substTerm,plug] using mono_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [monoO,monoF,embedOpen,sindStep,subst,subst_succT,substTerm] using mono_step (.var 0 : Term 2) (.var 1)

theorem mono_source {n : Nat} (a b : Term n) : Derives [] (monoF a b) := by
  have hs := Derives.sub (fun _=>b) mono_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,monoO,monoF,embedOpen,subst,instanceOf,subst_succT,substTerm,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

theorem mono_apply {n : Nat} {Γ : List (Form n)} (a b : Term n) (h : Derives Γ (.le a b)) : Derives Γ (.le a (succT b)) :=
  Derives.impE (weak0 (mono_source a b)) h

theorem self_ne_succ {n : Nat} {Γ : List (Form n)} (a : Term n) (ha : Derives Γ (.le a a)) :
    Derives Γ (.not (.eq a (succT a))) := by
  apply Derives.notI
  have he : Derives (.eq a (succT a)::Γ) (.eq a (succT a)) := Derives.hyp (by simp)
  exact Derives.notE (succ_not_le_self a) (replace_le_left he (Derives.weak (by intro q hq; simp [hq]) ha))

def reflO : OpenFormula 1 := .le (.var 0) (.var 0)
theorem reflO_base : BaseOpen reflO := BaseOpen.le (BaseTerm.var _) (BaseTerm.var _)

theorem refl_step {n : Nat} (a : Term n) : Derives [] (.imp (.le a a) (.le (succT a) (succT a))) := by
  apply Derives.impI
  have h : Derives [.le a a] (.le a a) := Derives.hyp (by simp)
  exact succ_le_intro a _ (mono_apply a a h) (self_ne_succ a h)

theorem refl_closed : Derives [] (.all (embedOpen reflO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction reflO reflO_base)) ?_) ?_
  · exact zero_le_term (C0:Term 0)
  · apply Derives.allI
    simpa only [reflO,embedOpen,sindStep,subst,substTerm] using refl_step (.var 0 : Term 1)

theorem refl_source {n : Nat} (a : Term n) : Derives [] (.le a a) := by
  have h := Derives.sub (Fin.elim0 : Sub 0 n) refl_closed
  have he := Derives.allE a h
  simpa only [List.map_nil,reflO,embedOpen,subst,instanceOf,substTerm,liftSub,plug] using he

def totalF {n : Nat} (a b : Term n) : Form n := .or (.le a b) (.le b a)
def totalO : OpenFormula 2 := .or (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0))
theorem totalO_base : BaseOpen totalO :=
  BaseOpen.or (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _)) (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))

theorem total_step {n : Nat} (a b : Term n) : Derives [] (.imp (totalF a b) (totalF (succT a) b)) := by
  apply Derives.impI
  have h : Derives [totalF a b] (totalF a b) := Derives.hyp (by simp)
  apply Derives.orE h
  · have he := em_obj (.eq a b)
    apply Derives.orE (weak0 he)
    · have hab : Derives [.eq a b,.le a b,totalF a b] (.eq a b) := Derives.hyp (by simp)
      apply Derives.orR
      exact mono_apply b a (replace_le_right (eq_symm_object hab) (weak0 (refl_source b)))
    · apply Derives.orL
      exact succ_le_intro a b (Derives.hyp (by simp)) (Derives.hyp (by simp))
  · exact Derives.orR (mono_apply b a (Derives.hyp (by simp)))

theorem total_closed : Derives [] (.all (embedOpen totalO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction totalO totalO_base)) ?_) ?_
  · exact Derives.orL (zero_le_term _)
  · apply Derives.allI
    simpa only [totalO,totalF,embedOpen,sindStep,subst,substTerm] using total_step (.var 0 : Term 2) (.var 1)

theorem total_source {n : Nat} (a b : Term n) : Derives [] (totalF a b) := by
  have hs := Derives.sub (fun _=>b) total_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,totalO,totalF,embedOpen,subst,instanceOf,substTerm,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

theorem succ_inj_source {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.eq (succT a) (succT b))) : Derives Γ (.eq a b) := by
  apply Derives.dne; apply Derives.notI
  have hh : Derives (.not (.eq a b)::Γ) (.eq (succT a) (succT b)) := Derives.weak (by intro q hq; simp [hq]) h
  apply Derives.orE (weak0 (total_source a b))
  · have hne : Derives (.le a b::.not (.eq a b)::Γ) (.not (.eq a b)) := Derives.hyp (by simp)
    have hl := succ_le_intro a b (Derives.hyp (by simp)) hne
    exact Derives.notE (succ_not_le_self b) (replace_le_left (Derives.weak (by intro q hq; simp [hq]) hh) hl)
  · have hne : Derives (.le b a::.not (.eq a b)::Γ) (.not (.eq b a)) := by
      apply Derives.notI
      have h1 : Derives (.eq b a::.le b a::.not (.eq a b)::Γ) (.not (.eq a b)) := Derives.hyp (by simp)
      have h2 : Derives (.eq b a::.le b a::.not (.eq a b)::Γ) (.eq b a) := Derives.hyp (by simp)
      exact Derives.notE h1 (eq_symm_object h2)
    have hl := succ_le_intro b a (Derives.hyp (by simp)) hne
    exact Derives.notE (succ_not_le_self a) (replace_le_left (eq_symm_object (Derives.weak (by intro q hq; simp [hq]) hh)) hl)

-- The order of successors reflects order of their predecessors.
def shiftF {n : Nat} (a b : Term n) : Form n :=
  .and (.imp (.le (succT a) (succT b)) (.le a b)) (.imp (.le a b) (.le (succT a) (succT b)))
def shiftO : OpenFormula 2 :=
  .and (.imp (.le (succT (.var 0)) (succT (.var 1))) (.le (.var 0) (.var 1)))
       (.imp (.le (.var 0) (.var 1)) (.le (succT (.var 0)) (succT (.var 1))))

theorem shiftO_base : BaseOpen shiftO := by
  let a : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let b : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  let sa : BaseTerm (succT (Term.var (0 : Fin 2))) := BaseTerm.succ _ (fun _=>a)
  let sb : BaseTerm (succT (Term.var (1 : Fin 2))) := BaseTerm.succ _ (fun _=>b)
  exact BaseOpen.and (BaseOpen.imp (BaseOpen.le sa sb) (BaseOpen.le a b))
    (BaseOpen.imp (BaseOpen.le a b) (BaseOpen.le sa sb))

theorem shift_base {n : Nat} (b : Term n) : Derives [] (shiftF C0 b) := by
  apply Derives.andI
  · apply Derives.impI; exact weak0 (zero_le_term b)
  · apply Derives.impI
    apply succ_le_intro C0 (succT b)
    · exact weak0 (zero_le_term _)
    · apply Derives.notI
      have h : Derives [.eq C0 (succT b),.le C0 b] (.eq C0 (succT b)) := Derives.hyp (by simp)
      exact Derives.notE (weak0 (succ_ne_zero_obj b)) (eq_symm_object h)

theorem shift_step {n : Nat} (a b : Term n) : Derives [] (.imp (shiftF a b) (shiftF (succT a) b)) := by
  apply Derives.impI; apply Derives.andI
  · apply Derives.impI
    have h : Derives [.le (succT (succT a)) (succT b),shiftF a b] (.le (succT (succT a)) (succT b)) := Derives.hyp (by simp)
    have ih : Derives [.le (succT (succT a)) (succT b),shiftF a b] (shiftF a b) := Derives.hyp (by simp)
    have hl := Derives.impE (Derives.andL ih) (succ_le_lower _ _ h)
    apply succ_le_intro a b hl
    apply Derives.notI
    have he : Derives [.eq a b,.le (succT (succT a)) (succT b),shiftF a b] (.eq a b) := Derives.hyp (by simp)
    exact Derives.notE (Derives.weak (by simp) (succ_le_neq (succT a) (succT b) h)) (unary_congr_obj .succ _ _ he)
  · apply Derives.impI
    have h : Derives [.le (succT a) b,shiftF a b] (.le (succT a) b) := Derives.hyp (by simp)
    have ih : Derives [.le (succT a) b,shiftF a b] (shiftF a b) := Derives.hyp (by simp)
    have hl := Derives.impE (Derives.andR ih) (succ_le_lower _ _ h)
    apply succ_le_intro (succT a) (succT b) hl
    apply Derives.notI
    have he : Derives [.eq (succT a) (succT b),.le (succT a) b,shiftF a b] (.eq (succT a) (succT b)) := Derives.hyp (by simp)
    exact Derives.notE (Derives.weak (by simp) (succ_le_neq a b h)) (succ_inj_source a b he)

theorem shift_closed : Derives [] (.all (embedOpen shiftO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction shiftO shiftO_base)) ?_) ?_
  · simpa only [pindBase,shiftO,shiftF,embedOpen,instanceOf,subst,subst_succT,substTerm,plug] using shift_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [shiftO,shiftF,embedOpen,sindStep,subst,subst_succT,substTerm] using shift_step (.var 0 : Term 2) (.var 1)

theorem shift_source {n : Nat} (a b : Term n) : Derives [] (shiftF a b) := by
  have hs := Derives.sub (fun _=>b) shift_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,shiftO,shiftF,embedOpen,subst,instanceOf,subst_succT,substTerm,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

-- Primitive successor boundary; separate from the formed lessCode boundary.
theorem primitive_succ_split {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.le (succT a) (succT b))) : Derives Γ (.or (.le (succT a) b) (.eq a b)) := by
  have hl := Derives.impE (Derives.andL (weak0 (shift_source a b))) h
  apply Derives.orE (weak0 (em_obj (.eq a b)))
  · exact Derives.orR (Derives.hyp (by simp))
  · exact Derives.orL (succ_le_intro a b (Derives.weak (by intro q hq; simp [hq]) hl) (Derives.hyp (by simp)))

def discF {n : Nat} (a b : Term n) : Form n :=
  .imp (.le a (succT b)) (.or (.le a b) (.eq a (succT b)))
def discO : OpenFormula 2 :=
  .imp (.le (.var 0) (succT (.var 1))) (.or (.le (.var 0) (.var 1)) (.eq (.var 0) (succT (.var 1))))

theorem discO_base : BaseOpen discO := by
  let a : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let b : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  let sb : BaseTerm (succT (Term.var (1 : Fin 2))) := BaseTerm.succ _ (fun _=>b)
  exact BaseOpen.imp (BaseOpen.le a sb) (BaseOpen.or (BaseOpen.le a b) (BaseOpen.eq a sb))

theorem disc_step {n : Nat} (a b : Term n) : Derives [] (.imp (discF a b) (discF (succT a) b)) := by
  -- In the successor case the previous induction hypothesis is not needed.
  apply Derives.impI
  apply Derives.impI
  have h : Derives [.le (succT a) (succT b),discF a b] (.le (succT a) (succT b)) := Derives.hyp (by simp)
  have hh := primitive_succ_split a b h
  apply Derives.orE hh
  · exact Derives.orL (Derives.hyp (by simp))
  · apply Derives.orR
    exact unary_congr_obj .succ a b (Derives.hyp (by simp))

theorem disc_closed : Derives [] (.all (embedOpen discO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction discO discO_base)) ?_) ?_
  · apply Derives.impI
    exact Derives.orL (weak0 (zero_le_term _))
  · apply Derives.allI
    simpa only [discO,discF,embedOpen,sindStep,subst,subst_succT,substTerm] using disc_step (.var 0 : Term 2) (.var 1)

theorem discrete_source {n : Nat} (a b : Term n) : Derives [] (discF a b) := by
  have hs := Derives.sub (fun _=>b) disc_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,discO,discF,embedOpen,subst,instanceOf,subst_succT,substTerm,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

def zeroLeO : OpenFormula 1 := .imp (.le (.var 0) C0) (.eq (.var 0) C0)
theorem zeroLeO_base : BaseOpen zeroLeO := by
  exact BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.zero _))
    (BaseOpen.eq (BaseTerm.var _) (BaseTerm.zero _))

theorem zeroLe_step {n : Nat} (a : Term n) :
    Derives [] (.imp (.imp (.le a C0) (.eq a C0)) (.imp (.le (succT a) C0) (.eq (succT a) C0))) := by
  apply Derives.impI; apply Derives.impI
  have h : Derives [.le (succT a) C0,.imp (.le a C0) (.eq a C0)] (.le (succT a) C0) := Derives.hyp (by simp)
  have ih : Derives [.le (succT a) C0,.imp (.le a C0) (.eq a C0)] (.imp (.le a C0) (.eq a C0)) := Derives.hyp (by simp)
  exact Derives.falseE (Derives.notE (succ_le_neq a C0 h) (Derives.impE ih (succ_le_lower a C0 h)))

theorem zeroLe_closed : Derives [] (.all (embedOpen zeroLeO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction zeroLeO zeroLeO_base)) ?_) ?_
  · apply Derives.impI; simpa only [embedOpen,subst,subst_const_zero,substTerm,plug] using (Derives.eqRefl (C0 : Term 0) : Derives [(.le C0 C0)] (.eq C0 C0))
  · apply Derives.allI
    simpa only [zeroLeO,embedOpen,sindStep,subst,subst_const_zero,substTerm] using zeroLe_step (.var 0 : Term 1)

theorem zeroLe_source {n : Nat} (a : Term n) : Derives [] (.imp (.le a C0) (.eq a C0)) := by
  have hs := Derives.sub (Fin.elim0 : Sub 0 n) zeroLe_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,zeroLeO,embedOpen,subst,instanceOf,subst_const_zero,substTerm,liftSub,plug] using he

def antiF {n : Nat} (a b : Term n) : Form n :=
  .imp (.and (.le a b) (.le b a)) (.eq a b)
def antiO : OpenFormula 2 :=
  .imp (.and (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0))) (.eq (.var 0) (.var 1))
theorem antiO_base : BaseOpen antiO := by
  let a : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let b : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  exact BaseOpen.imp (BaseOpen.and (BaseOpen.le a b) (BaseOpen.le b a)) (BaseOpen.eq a b)

theorem anti_base {n : Nat} (b : Term n) : Derives [] (antiF C0 b) := by
  apply Derives.impI
  have h : Derives [.and (.le C0 b) (.le b C0)] (.and (.le C0 b) (.le b C0)) := Derives.hyp (by simp)
  exact eq_symm_object (Derives.impE (weak0 (zeroLe_source b)) (Derives.andR h))

theorem anti_step {n : Nat} (a b : Term n) : Derives [] (.imp (antiF a b) (antiF (succT a) b)) := by
  apply Derives.impI; apply Derives.impI
  let g : Form n := .and (.le (succT a) b) (.le b (succT a))
  let h : Derives [g,antiF a b] g := Derives.hyp (by simp)
  have ih : Derives [g,antiF a b] (antiF a b) := Derives.hyp (by simp)
  have hsplit := Derives.impE (weak0 (discrete_source b a)) (Derives.andR h)
  apply Derives.orE hsplit
  · have ha : Derives [.le b a,g,antiF a b] (.le a b) := Derives.weak (by simp) (succ_le_lower a b (Derives.andL h))
    have hb : Derives [.le b a,g,antiF a b] (.le b a) := Derives.hyp (by simp)
    have he := Derives.impE (Derives.weak (by simp) ih) (Derives.andI ha hb)
    exact Derives.falseE (Derives.notE (Derives.weak (by simp) (succ_le_neq a b (Derives.andL h))) he)
  · exact eq_symm_object (Derives.hyp (by simp))

theorem anti_closed : Derives [] (.all (embedOpen antiO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction antiO antiO_base)) ?_) ?_
  · simpa only [pindBase,antiO,antiF,embedOpen,instanceOf,subst,substTerm,plug] using anti_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [antiO,antiF,embedOpen,sindStep,subst,substTerm] using anti_step (.var 0 : Term 2) (.var 1)

theorem anti_source {n : Nat} (a b : Term n) : Derives [] (antiF a b) := by
  have hs := Derives.sub (fun _=>b) anti_closed
  have he := Derives.allE a hs
  simpa only [List.map_nil,antiO,antiF,embedOpen,subst,instanceOf,substTerm,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

def transF {n : Nat} (a b c : Term n) : Form n :=
  .imp (.and (.le a b) (.le b c)) (.le a c)
def transO : OpenFormula 3 :=
  .imp (.and (.le (.var 0) (.var 1)) (.le (.var 1) (.var 2))) (.le (.var 0) (.var 2))
theorem transO_base : BaseOpen transO := by
  exact BaseOpen.imp (BaseOpen.and (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))
    (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))) (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _))

theorem trans_step {n : Nat} (a b c : Term n) : Derives [] (.imp (transF a b c) (transF (succT a) b c)) := by
  apply Derives.impI; apply Derives.impI
  let g : Form n := .and (.le (succT a) b) (.le b c)
  have h : Derives [g,transF a b c] g := Derives.hyp (by simp)
  have ih : Derives [g,transF a b c] (transF a b c) := Derives.hyp (by simp)
  have ha := succ_le_lower a b (Derives.andL h)
  have hb := Derives.andR h
  have hle := Derives.impE ih (Derives.andI ha hb)
  apply succ_le_intro a c hle
  apply Derives.notI
  have he : Derives [.eq a c,g,transF a b c] (.eq a c) := Derives.hyp (by simp)
  have hba : Derives [.eq a c,g,transF a b c] (.le b a) := replace_le_right (eq_symm_object he) (Derives.weak (by simp) hb)
  have hab : Derives [.eq a c,g,transF a b c] (.le a b) := Derives.weak (by simp) ha
  exact Derives.notE (Derives.weak (by simp) (succ_le_neq a b (Derives.andL h)))
    (Derives.impE (weak0 (anti_source a b)) (Derives.andI hab hba))

theorem orderTrans_source : Derives [] orderTrans := by
  have hc : Derives [] (.all (embedOpen transO)) := by
    refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction transO transO_base)) ?_) ?_
    · apply Derives.impI; exact weak0 (zero_le_term _)
    · apply Derives.allI
      simpa only [transO,transF,embedOpen,sindStep,subst,substTerm] using trans_step (.var 0 : Term 3) (.var 1) (.var 2)
  have hs := Derives.sub (Fin.cases (.var 1 : Term 3) (fun _=>.var 2)) hc
  have he := Derives.allE (.var 0) hs
  have hform : instanceOf (subst (liftSub (Fin.cases (.var 1 : Term 3) (fun _=>.var 2))) (embedOpen transO)) (.var 0) = orderTrans := by rfl
  simpa only [List.map_nil,hform] using he

theorem historical_mulClosure_source : Derives [] mulClosure := mulClosure_from_trans orderTrans_source

def strictF {n : Nat} (a b : Term n) : Form n := .and (.le a b) (.not (.eq a b))
-- Exact corresponding primitive boundary, before proving the formed comparison.
theorem primitive_strict_succ {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (strictF a (succT b))) :
    Derives Γ (.or (strictF a b) (.eq a b)) := by
  have hd := Derives.impE (weak0 (discrete_source a b)) (Derives.andL h)
  apply Derives.orE hd
  · apply Derives.orE (weak0 (em_obj (.eq a b)))
    · exact Derives.orR (Derives.hyp (by simp))
    · exact Derives.orL (Derives.andI (Derives.hyp (by simp)) (Derives.hyp (by simp)))
  · exact Derives.falseE (Derives.notE (Derives.weak (by intro q hq; simp [hq]) (Derives.andR h)) (Derives.hyp (by simp)))

def doubleF {n : Nat} (a b : Term n) : Form n := .imp (.le a b) (.le (mulT C2 a) (mulT C2 b))
-- Induct on the *right* argument, not arbitrary machine or scan semantics.
def doubleO : OpenFormula 2 :=
  .imp (.le (.var 1) (.var 0)) (.le (mulT C2 (.var 1)) (mulT C2 (.var 0)))
theorem doubleO_base : BaseOpen doubleO := by
  have c : BaseTerm (C2 : Term 2) := BaseTerm.succ _ (fun _=>BaseTerm.succ _ (fun _=>BaseTerm.zero _))
  have d (j : Fin 2) : BaseTerm (mulT C2 (.var j)) := by
    apply BaseTerm.mul
    intro k; cases k using Fin.cases
    · exact c
    · exact BaseTerm.var _
  exact BaseOpen.imp (BaseOpen.le (BaseTerm.var _) (BaseTerm.var _)) (BaseOpen.le (d 1) (d 0))

theorem double_base {n : Nat} (a : Term n) : Derives [] (doubleF a C0) := by
  apply Derives.impI
  have h : Derives [.le a C0] (.le a C0) := Derives.hyp (by simp)
  have he := Derives.impE (weak0 (zeroLe_source a)) h
  have hm := binary_congr_right .mul C2 a C0 he
  exact replace_le_left (eq_symm_object hm) (weak0 (refl_source (mulT C2 C0)))

theorem double_step {n : Nat} (a b : Term n) : Derives [] (.imp (doubleF a b) (doubleF a (succT b))) := by
  apply Derives.impI; apply Derives.impI
  have h : Derives [.le a (succT b),doubleF a b] (.le a (succT b)) := Derives.hyp (by simp)
  have hsplit := Derives.impE (weak0 (discrete_source a b)) h
  apply Derives.orE hsplit
  · have hi : Derives [.le a b,.le a (succT b),doubleF a b] (doubleF a b) := Derives.hyp (by simp)
    have hl := Derives.impE hi (Derives.hyp (by simp))
    have h1 := mono_apply (mulT C2 a) (mulT C2 b) hl
    have h2 := mono_apply (mulT C2 a) (succT (mulT C2 b)) h1
    exact replace_le_right (eq_symm_object (weak0 (double_succ_obj b))) h2
  · have he : Derives [.eq a (succT b),.le a (succT b),doubleF a b] (.eq a (succT b)) := Derives.hyp (by simp)
    have hm := binary_congr_right .mul C2 a (succT b) he
    exact replace_le_left (eq_symm_object hm) (weak0 (refl_source (mulT C2 (succT b))))

theorem double_closed : Derives [] (.all (embedOpen doubleO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction doubleO doubleO_base)) ?_) ?_
  · simpa only [pindBase,doubleO,doubleF,embedOpen,instanceOf,subst,subst_binary,subst_c2,substTerm,plug,mulT] using double_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [doubleO,doubleF,embedOpen,sindStep,subst,subst_binary,subst_c2,substTerm,mulT] using double_step (.var 1 : Term 2) (.var 0)

theorem double_mono_source {n : Nat} (a b : Term n) : Derives [] (doubleF a b) := by
  have hs := Derives.sub (fun _=>a) double_closed
  have he := Derives.allE b hs
  simpa only [List.map_nil,doubleO,doubleF,embedOpen,subst,instanceOf,subst_binary,subst_c2,substTerm,mulT,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

theorem double_margin_source {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (strictF a b)) : Derives Γ (.le (succT (succT (mulT C2 a))) (mulT C2 b)) := by
  have hs := succ_le_intro a b (Derives.andL h) (Derives.andR h)
  have hm := Derives.impE (weak0 (double_mono_source (succT a) b)) hs
  exact replace_le_left (weak0 (double_succ_obj a)) hm

theorem double_inj_source {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.eq (mulT C2 a) (mulT C2 b))) : Derives Γ (.eq a b) := by
  apply Derives.dne; apply Derives.notI
  have he : Derives (.not (.eq a b)::Γ) (.eq (mulT C2 a) (mulT C2 b)) := Derives.weak (by intro q hq; simp [hq]) h
  apply Derives.orE (weak0 (total_source a b))
  · have hne : Derives (.le a b::.not (.eq a b)::Γ) (.not (.eq a b)) := Derives.hyp (by simp)
    have hh := double_margin_source a b (Derives.andI (Derives.hyp (by simp)) hne)
    have hl := succ_le_lower _ _ hh
    exact Derives.notE (succ_not_le_self (mulT C2 a)) (replace_le_right (eq_symm_object (Derives.weak (by intro q hq; simp [hq]) he)) hl)
  · let C : List (Form n) := .le b a::.not (.eq a b)::Γ
    have hne : Derives C (.not (.eq b a)) := by
      apply Derives.notI
      have h1 : Derives (.eq b a::C) (.not (.eq a b)) := Derives.hyp (by simp [C])
      have h2 : Derives (.eq b a::C) (.eq b a) := Derives.hyp (by simp [C])
      exact Derives.notE h1 (eq_symm_object h2)
    have hh := double_margin_source b a (Derives.andI (Derives.hyp (by simp [C])) hne)
    have hl := succ_le_lower _ _ hh
    exact Derives.notE (succ_not_le_self (mulT C2 b)) (replace_le_right (Derives.weak (by intro q hq; simp [C,hq]) he) hl)

-- Exact original bit0 Code, including its previously guarded even-zero branch.
theorem even_bit_source {n : Nat} (a : Term n) : Derives [] (.eq (unary bit0Code (mulT C2 a)) C0) := by
  have h : Derives [] (.imp (.not (.eq (.var 0) (C0:Term 1))) (.eq (unary bit0Code (mulT C2 (.var 0))) C0)) := by
    rw [mulT_eq,←appY_unary]; exact bit_even_obj
  have he : Derives [] (.imp (.not (.eq a C0)) (.eq (unary bit0Code (mulT C2 a)) C0)) := by
    have hs := Derives.sub (fun _=>a) h
    simpa only [List.map_nil,subst,subst_unary,subst_const_zero,mulT,subst_binary,subst_c2,substTerm] using hs
  apply Derives.orE (em_obj (.eq a C0))
  · have ha : Derives [.eq a C0] (.eq a C0) := Derives.hyp (by simp)
    have hm := eq_trans_obj (binary_congr_right .mul C2 a C0 ha) (weak0 (mul_zero_obj C2))
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ hm) (weak0 bit_zero_ground_at)
  · exact Derives.impE (weak0 he) (Derives.hyp (by simp))

theorem odd_bit_source {n : Nat} (a : Term n) : Derives [] (.eq (unary bit0Code (succT (mulT C2 a))) C1) := by
  have h : Derives [] (.eq (unary bit0Code (succT (mulT C2 (.var 0)))) (C1:Term 1)) := by
    rw [mulT_eq,←appY_unary]; exact bit_odd_obj
  have hs := Derives.sub (fun _=>a) h
  simpa only [List.map_nil,subst,subst_unary,subst_const_one,subst_succT,mulT,subst_binary,subst_c2,substTerm] using hs

theorem even_odd_contradiction {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (he : Derives Γ (.eq (mulT C2 a) (succT (mulT C2 b)))) : Derives Γ .falsum := by
  have h0 := eq_symm_object (weak0 (even_bit_source a) : Derives Γ (.eq (unary bit0Code (mulT C2 a)) C0))
  have h1 : Derives Γ (.eq (unary bit0Code (succT (mulT C2 b))) C1) := weak0 (odd_bit_source b)
  have h01 := eq_trans_obj h0 (eq_trans_obj (unary_congr_obj bit0Code _ _ he) h1)
  have hz := Derives.sub (Fin.elim0 : Sub 0 n) zero_ne_one_object
  have hne : Derives [] (.not (.eq (C0:Term n) C1)) := by
    simpa only [List.map_nil,subst,subst_const_zero,subst_const_one] using hz
  exact Derives.notE (weak0 hne) h01

def digitT {n : Nat} (b : Bool) (a : Term n) : Term n := if b then succT (mulT C2 a) else mulT C2 a

theorem digit_eq_tails {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b : Term n)
    (he : Derives Γ (.eq (digitT ea a) (digitT eb b))) : Derives Γ (.eq a b) := by
  cases ea <;> cases eb
  · exact double_inj_source a b he
  · exact Derives.falseE (even_odd_contradiction a b he)
  · exact Derives.falseE (even_odd_contradiction b a (eq_symm_object he))
  · exact double_inj_source a b (succ_inj_source _ _ he)

def carryF {n : Nat} (a b : Term n) : Form n := .or (.eq b a) (.eq b (succT a))

theorem digit_carry_tails {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b : Term n)
    (he : Derives Γ (.eq (digitT eb b) (succT (digitT ea a)))) : Derives Γ (carryF a b) := by
  cases ea <;> cases eb
  · exact Derives.falseE (even_odd_contradiction b a he)
  · exact Derives.orL (double_inj_source b a (succ_inj_source _ _ he))
  · have hx : Derives Γ (.eq (mulT C2 b) (mulT C2 (succT a))) := eq_trans_obj he (eq_symm_object (weak0 (double_succ_obj a)))
    exact Derives.orR (double_inj_source b _ hx)
  · have hx : Derives Γ (.eq (succT (mulT C2 b)) (mulT C2 (succT a))) := eq_trans_obj he (eq_symm_object (weak0 (double_succ_obj a)))
    exact Derives.falseE (even_odd_contradiction (succT a) b (eq_symm_object hx))

theorem carry_digit_branch {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (x y a b : Term n)
    (ha : Derives Γ (.eq x (digitT ea a))) (hb : Derives Γ (.eq y (digitT eb b)))
    (hc : Derives Γ (carryF x y)) : Derives Γ (carryF a b) := by
  apply Derives.orE hc
  · have h : Derives (.eq y x::Γ) (.eq y x) := Derives.hyp (by simp)
    have hd := eq_trans_obj (eq_symm_object (Derives.weak (by intro q hq; simp [hq]) hb))
      (eq_trans_obj h (Derives.weak (by intro q hq; simp [hq]) ha))
    exact Derives.orL (digit_eq_tails eb ea b a hd)
  · have h : Derives (.eq y (succT x)::Γ) (.eq y (succT x)) := Derives.hyp (by simp)
    have hd := eq_trans_obj (eq_symm_object (Derives.weak (by intro q hq; simp [hq]) hb))
      (eq_trans_obj h (unary_congr_obj .succ _ _ (Derives.weak (by intro q hq; simp [hq]) ha)))
    exact digit_carry_tails ea eb a b hd

theorem msp_carry_source {n : Nat} {Γ : List (Form n)} (x y i : Term n)
    (h : Derives Γ (carryF (mspT x i) (mspT y i))) :
    Derives Γ (carryF (mspT x (succT i)) (mspT y (succT i))) := by
  let a := mspT x (succT i); let b := mspT y (succT i)
  let u := mspT x i; let v := mspT y i
  have hpx : Derives Γ (.or (.eq u (digitT false a)) (.eq u (digitT true a))) := weak0 (msp_parity_obj x i)
  have hpy : Derives Γ (.or (.eq v (digitT false b)) (.eq v (digitT true b))) := weak0 (msp_parity_obj y i)
  apply Derives.orE hpx
  · apply Derives.orE (Derives.weak (by intro q hq; simp [hq]) hpy)
    · exact carry_digit_branch false false u v a b (Derives.hyp (by simp)) (Derives.hyp (by simp))
        (Derives.weak (by intro q hq; simp [hq]) h)
    · exact carry_digit_branch false true u v a b (Derives.hyp (by simp)) (Derives.hyp (by simp))
        (Derives.weak (by intro q hq; simp [hq]) h)
  · apply Derives.orE (Derives.weak (by intro q hq; simp [hq]) hpy)
    · exact carry_digit_branch true false u v a b (Derives.hyp (by simp)) (Derives.hyp (by simp))
        (Derives.weak (by intro q hq; simp [hq]) h)
    · exact carry_digit_branch true true u v a b (Derives.hyp (by simp)) (Derives.hyp (by simp))
        (Derives.weak (by intro q hq; simp [hq]) h)

-- The full arbitrary high-tail successor carry law is primitive-L open.
def carryO : OpenFormula 2 :=
  .or (.eq (mspT (succT (.var 1)) (.var 0)) (mspT (.var 1) (.var 0)))
      (.eq (mspT (succT (.var 1)) (.var 0)) (succT (mspT (.var 1) (.var 0))))

theorem carryO_base : BaseOpen carryO := by
  let a : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  let i : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let sa : BaseTerm (succT (Term.var (1 : Fin 2))) := BaseTerm.succ _ (fun _=>a)
  let ma : BaseTerm (mspT (.var 1 : Term 2) (.var 0)) := by
    apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact a
    · exact i
  let msa : BaseTerm (mspT (succT (.var 1 : Term 2)) (.var 0)) := by
    apply BaseTerm.msp; intro j; cases j using Fin.cases
    · exact sa
    · exact i
  exact BaseOpen.or (BaseOpen.eq msa ma) (BaseOpen.eq msa (BaseTerm.succ _ (fun _=>ma)))

theorem carry_base {n : Nat} (a : Term n) :
    Derives [] (carryF (mspT a C0) (mspT (succT a) C0)) := by
  exact Derives.orR (eq_trans_obj (msp_zero_obj (succT a))
    (unary_congr_obj .succ _ _ (eq_symm_object (msp_zero_obj a))))

theorem carry_step {n : Nat} (a i : Term n) :
    Derives [] (.imp (carryF (mspT a i) (mspT (succT a) i))
      (carryF (mspT a (succT i)) (mspT (succT a) (succT i)))) := by
  apply Derives.impI
  exact msp_carry_source a (succT a) i (Derives.hyp (by simp))

theorem carry_closed : Derives [] (.all (embedOpen carryO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction carryO carryO_base)) ?_) ?_
  · simpa only [pindBase,carryO,carryF,embedOpen,instanceOf,subst,subst_binary,subst_succT,substTerm,plug,mspT] using carry_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [carryO,carryF,embedOpen,sindStep,subst,subst_binary,subst_succT,substTerm,mspT] using carry_step (.var 1 : Term 2) (.var 0)

theorem all_msp_carry_source {n : Nat} (a i : Term n) :
    Derives [] (carryF (mspT a i) (mspT (succT a) i)) := by
  have hs := Derives.sub (fun _=>a) carry_closed
  have he := Derives.allE i hs
  simpa only [List.map_nil,carryO,carryF,embedOpen,subst,instanceOf,subst_binary,subst_succT,substTerm,mspT,liftSub,Fin.cases_zero,Fin.cases_succ,plug,subst_weaken_term,Fin.isValue,cases_one_obj] using he

-- Exact lexicographic order transition lemma for the original low digits.
theorem digit_strict_source {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b : Term n)
    (h : Derives Γ (strictF a b)) : Derives Γ (strictF (digitT ea a) (digitT eb b)) := by
  have hm := double_margin_source a b h
  have hn : Derives Γ (.le (succT (digitT ea a)) (digitT eb b)) := by
    cases ea <;> cases eb
    · exact succ_le_lower _ _ hm
    · exact mono_apply _ _ (succ_le_lower _ _ hm)
    · exact hm
    · exact mono_apply _ _ hm
  exact Derives.andI (succ_le_lower _ _ hn) (succ_le_neq _ _ hn)

theorem strict_reverse_impossible {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (strictF b a)) (h' : Derives Γ (strictF a b)) : Derives Γ .falsum :=
  Derives.notE (Derives.andR h) (Derives.impE (weak0 (anti_source b a))
    (Derives.andI (Derives.andL h) (Derives.andL h')))

theorem digit_same_eq {n : Nat} {Γ : List (Form n)} (ea : Bool) (a b : Term n)
    (h : Derives Γ (.eq a b)) : Derives Γ (.eq (digitT ea a) (digitT ea b)) := by
  have hm := binary_congr_right .mul C2 a b h
  cases ea
  · exact hm
  · exact unary_congr_obj .succ _ _ hm

theorem digit_same_strict {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.eq a b)) : Derives Γ (strictF (digitT false a) (digitT true b)) := by
  have hm := binary_congr_right .mul C2 a b h
  have hh : Derives Γ (.le (succT (mulT C2 a)) (succT (mulT C2 b))) :=
    replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hm)) (weak0 (refl_source (succT (mulT C2 b))))
  exact Derives.andI (succ_le_lower _ _ hh) (succ_le_neq _ _ hh)

def triF {n : Nat} (a b : Term n) : Form n :=
  .or (strictF a b) (.or (.eq a b) (strictF b a))

theorem tri_source {n : Nat} (a b : Term n) : Derives [] (triF a b) := by
  apply Derives.orE (em_obj (.eq a b))
  · exact Derives.orR (Derives.orL (Derives.hyp (by simp)))
  · apply Derives.orE (weak0 (total_source a b))
    · exact Derives.orL (Derives.andI (Derives.hyp (by simp)) (Derives.hyp (by simp)))
    · apply Derives.orR; apply Derives.orR; apply Derives.andI
      · exact Derives.hyp (by simp)
      · apply Derives.notI
        have h1 : Derives [.eq b a,.le b a,.not (.eq a b)] (.not (.eq a b)) := Derives.hyp (by simp)
        have h2 : Derives [.eq b a,.le b a,.not (.eq a b)] (.eq b a) := Derives.hyp (by simp)
        exact Derives.notE h1 (eq_symm_object h2)

-- Arithmetic lex state: strict high-tail order, with prior lower flag if equal.
def lexF {n : Nat} (a b r : Term n) : Form n :=
  .or (strictF a b) (.and (.eq a b) (.eq r C1))
def nextDigit (ea eb : Bool) (r : Term n) : Term n := if ea == eb then r else if eb then C1 else C0

theorem lex_of_strict {n : Nat} {Γ : List (Form n)} (a b r : Term n)
    (h : Derives Γ (strictF a b)) : Derives Γ (lexF a b r) := Derives.orL h

theorem lex_reverse_false {n : Nat} {Γ : List (Form n)} (a b r : Term n)
    (hr : Derives Γ (strictF b a)) (hl : Derives Γ (lexF a b r)) : Derives Γ .falsum := by
  apply Derives.orE hl
  · exact strict_reverse_impossible a b (Derives.weak (by intro q hq; simp [hq]) hr) (Derives.hyp (by simp))
  · have he : Derives (.and (.eq a b) (.eq r C1)::Γ) (.and (.eq a b) (.eq r C1)) := Derives.hyp (by simp)
    exact Derives.notE (Derives.weak (by intro q hq; simp [hq]) (Derives.andR hr)) (eq_symm_object (Derives.andL he))

theorem lex_eq_flag {n : Nat} {Γ : List (Form n)} (a b r : Term n)
    (he : Derives Γ (.eq a b)) (hl : Derives Γ (lexF a b r)) : Derives Γ (.eq r C1) := by
  apply Derives.orE hl
  · have h : Derives (strictF a b::Γ) (strictF a b) := Derives.hyp (by simp)
    exact Derives.falseE (Derives.notE (Derives.andR h) (Derives.weak (by intro q hq; simp [hq]) he))
  · have hs : Derives (.and (.eq a b) (.eq r C1)::Γ) (.and (.eq a b) (.eq r C1)) := Derives.hyp (by simp)
    exact Derives.andR hs

theorem lex_eq_intro {n : Nat} {Γ : List (Form n)} (a b r : Term n)
    (he : Derives Γ (.eq a b)) (hr : Derives Γ (.eq r C1)) : Derives Γ (lexF a b r) :=
  Derives.orR (Derives.andI he hr)

theorem lex_digit_eq_fwd {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b r : Term n)
    (he : Derives Γ (.eq a b)) (h : Derives Γ (lexF (digitT ea a) (digitT eb b) r)) :
    Derives Γ (lexF a b (nextDigit ea eb r)) := by
  cases ea <;> cases eb
  · exact lex_eq_intro _ _ _ he (lex_eq_flag _ _ _ (digit_same_eq false a b he) h)
  · exact lex_eq_intro _ _ _ he (Derives.eqRefl C1)
  · exact Derives.falseE (lex_reverse_false _ _ r (digit_same_strict b a (eq_symm_object he)) h)
  · exact lex_eq_intro _ _ _ he (lex_eq_flag _ _ _ (digit_same_eq true a b he) h)

theorem lex_digit_eq_back {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b r : Term n)
    (he : Derives Γ (.eq a b)) (h : Derives Γ (lexF a b (nextDigit ea eb r))) :
    Derives Γ (lexF (digitT ea a) (digitT eb b) r) := by
  cases ea <;> cases eb
  · exact lex_eq_intro _ _ _ (digit_same_eq false a b he) (lex_eq_flag _ _ _ he h)
  · exact lex_of_strict _ _ _ (digit_same_strict a b he)
  · have h01 : Derives Γ (.eq (C0:Term n) C1) := lex_eq_flag _ _ _ he h
    have hs := Derives.sub (Fin.elim0 : Sub 0 n) zero_ne_one_object
    have hn : Derives [] (.not (.eq (C0:Term n) C1)) := by
      simpa only [List.map_nil,subst,subst_const_zero,subst_const_one] using hs
    exact Derives.falseE (Derives.notE (weak0 hn) h01)
  · exact lex_eq_intro _ _ _ (digit_same_eq true a b he) (lex_eq_flag _ _ _ he h)

theorem lex_digit_fwd {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b r : Term n)
    (h : Derives Γ (lexF (digitT ea a) (digitT eb b) r)) :
    Derives Γ (lexF a b (nextDigit ea eb r)) := by
  apply Derives.orE (weak0 (tri_source a b))
  · exact lex_of_strict _ _ _ (Derives.hyp (by simp))
  · have ht : Derives (.or (.eq a b) (strictF b a)::Γ) (.or (.eq a b) (strictF b a)) := Derives.hyp (by simp)
    apply Derives.orE ht
    · exact lex_digit_eq_fwd ea eb a b r (Derives.hyp (by simp)) (Derives.weak (by intro q hq; simp [hq]) h)
    · have hr : Derives (strictF b a::.or (.eq a b) (strictF b a)::Γ) (strictF b a) := Derives.hyp (by simp)
      have hd := digit_strict_source eb ea b a hr
      exact Derives.falseE (lex_reverse_false _ _ r hd (Derives.weak (by intro q hq; simp [hq]) h))

theorem lex_digit_back {n : Nat} {Γ : List (Form n)} (ea eb : Bool) (a b r : Term n)
    (h : Derives Γ (lexF a b (nextDigit ea eb r))) :
    Derives Γ (lexF (digitT ea a) (digitT eb b) r) := by
  apply Derives.orE (weak0 (tri_source a b))
  · have hr : Derives (strictF a b::Γ) (strictF a b) := Derives.hyp (by simp)
    exact lex_of_strict _ _ _ (digit_strict_source ea eb a b hr)
  · have ht : Derives (.or (.eq a b) (strictF b a)::Γ) (.or (.eq a b) (strictF b a)) := Derives.hyp (by simp)
    apply Derives.orE ht
    · exact lex_digit_eq_back ea eb a b r (Derives.hyp (by simp)) (Derives.weak (by intro q hq; simp [hq]) h)
    · have hr : Derives (strictF b a::.or (.eq a b) (strictF b a)::Γ) (strictF b a) := Derives.hyp (by simp)
      exact Derives.falseE (lex_reverse_false a b _ hr (Derives.weak (by intro q hq; simp [hq]) h))

theorem lex_transport {n : Nat} {Γ : List (Form n)} (a b r a' b' r' : Term n)
    (ha : Derives Γ (.eq a a')) (hb : Derives Γ (.eq b b')) (hr : Derives Γ (.eq r r'))
    (h : Derives Γ (lexF a b r)) : Derives Γ (lexF a' b' r') := by
  apply Derives.orE h
  · have ht : Derives (strictF a b::Γ) (strictF a b) := Derives.hyp (by simp)
    have haa : Derives (strictF a b::Γ) (.eq a a') := Derives.weak (by intro q hq; simp [hq]) ha
    have hbb : Derives (strictF a b::Γ) (.eq b b') := Derives.weak (by intro q hq; simp [hq]) hb
    apply Derives.orL; apply Derives.andI
    · exact replace_le_right hbb (replace_le_left haa (Derives.andL ht))
    · apply Derives.notI
      have he : Derives (.eq a' b'::strictF a b::Γ) (.eq a' b') := Derives.hyp (by simp)
      have h1 : Derives (.eq a' b'::strictF a b::Γ) (.eq a a') := Derives.weak (by intro q hq; simp [hq]) haa
      have h2 : Derives (.eq a' b'::strictF a b::Γ) (.eq b b') := Derives.weak (by intro q hq; simp [hq]) hbb
      exact Derives.notE (Derives.weak (by intro q hq; simp [hq]) (Derives.andR ht)) (eq_trans_obj h1 (eq_trans_obj he (eq_symm_object h2)))
  · have ht : Derives (.and (.eq a b) (.eq r C1)::Γ) (.and (.eq a b) (.eq r C1)) := Derives.hyp (by simp)
    have haa : Derives (.and (.eq a b) (.eq r C1)::Γ) (.eq a a') := Derives.weak (by intro q hq; simp [hq]) ha
    have hbb : Derives (.and (.eq a b) (.eq r C1)::Γ) (.eq b b') := Derives.weak (by intro q hq; simp [hq]) hb
    have hrr : Derives (.and (.eq a b) (.eq r C1)::Γ) (.eq r r') := Derives.weak (by intro q hq; simp [hq]) hr
    exact lex_eq_intro _ _ _ (eq_trans_obj (eq_symm_object haa) (eq_trans_obj (Derives.andL ht) hbb))
      (eq_trans_obj (eq_symm_object hrr) (Derives.andR ht))

theorem bit_digit_source {n : Nat} {Γ : List (Form n)} (e : Bool) (x i a : Term n)
    (h : Derives Γ (.eq (mspT x i) (digitT e a))) : Derives Γ (.eq (bitT x i) (cv e)) := by
  cases e
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ h) (weak0 (even_bit_source a))
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ h) (weak0 (odd_bit_source a))

theorem xor_ground_source {n : Nat} (u v : Bool) : Derives [] (.eq (xorT (cv u : Term n) (cv v)) (cv (xor u v))) := by
  cases u <;> cases v
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ (add_zero_obj C0)) bit_zero_ground_at
  · have he := Derives.sub (Fin.elim0 : Sub 0 n) bit_one_ground
    have hh : Derives [] (.eq (unary bit0Code (C1:Term n)) C1) := by
      simpa only [List.map_nil,subst,subst_unary,subst_const_one] using he
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ (zero_add_bit true)) hh
  · have he := Derives.sub (Fin.elim0 : Sub 0 n) bit_one_ground
    have hh : Derives [] (.eq (unary bit0Code (C1:Term n)) C1) := by
      simpa only [List.map_nil,subst,subst_unary,subst_const_one] using he
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ (add_zero_obj C1)) hh
  · have he := Derives.sub (Fin.elim0 : Sub 0 n) bit_two_ground
    have hh : Derives [] (.eq (unary bit0Code (C2:Term n)) C0) := by
      simpa only [List.map_nil,subst,subst_unary,subst_c2,subst_const_zero] using he
    have ha : Derives [] (.eq (addT (C1:Term n) C1) C2) :=
      eq_trans_obj (add_succ_obj C1 C0) (unary_congr_obj .succ _ _ (add_zero_obj C1))
    exact eq_trans_obj (unary_congr_obj bit0Code _ _ ha) hh

theorem eqBit_ground_source {n : Nat} (u v : Bool) : Derives [] (.eq (eqBitT (cv u : Term n) (cv v)) (cv (u == v))) := by
  cases u <;> cases v <;> exact eq_trans_obj (neg_congr _ _ (xor_ground_source _ _)) (neg_ground _)

theorem eqBit_congr_source {n : Nat} {Γ : List (Form n)} (a b a' b' : Term n)
    (ha : Derives Γ (.eq a a')) (hb : Derives Γ (.eq b b')) :
    Derives Γ (.eq (eqBitT a b) (eqBitT a' b')) :=
  neg_congr _ _ (unary_congr_obj bit0Code _ _
    (eq_trans_obj (binary_congr_left .add a a' b ha) (binary_congr_right .add a' b b' hb)))

theorem lessStep_formula {n : Nat} (r p a b : Term n) :
    Derives [] (.eq (quaternary lessStep r p a b)
      (chooseT (eqBitT (bitT a (lenT p)) (bitT b (lenT p))) r (bitT b (lenT p)))) := by
  let t := chooseT (eqBitT (bitT (.var 2 : Term 4) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1)))) (.var 0) (bitT (.var 3) (lenT (.var 1)))
  let s : Sub 4 n := Fin.cases r (Fin.cases p (Fin.cases a (fun _=>b)))
  have h0 : s 0=r := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=a := rfl
  have h3 : s 3=b := rfl
  have ht : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  have hs := Derives.sub s ht
  unfold lessStep quaternary
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,t,chooseT,eqBitT,bitT,negT,xorT,
    addT,mulT,succT,mspT,lenT,subst_binary,subst_unary,substTerm,h0,h1,h2,h3,s] using hs

theorem nextDigit_congr {n : Nat} {Γ : List (Form n)} (u v : Bool) (r r' : Term n)
    (h : Derives Γ (.eq r r')) : Derives Γ (.eq (nextDigit u v r) (nextDigit u v r')) := by
  cases u <;> cases v
  · exact h
  · exact Derives.eqRefl _
  · exact Derives.eqRefl _
  · exact h

theorem lessStep_digit_result {n : Nat} {Γ : List (Form n)} (u v : Bool) (r p a b : Term n)
    (ha : Derives Γ (.eq (bitT a (lenT p)) (cv u)))
    (hb : Derives Γ (.eq (bitT b (lenT p)) (cv v)))
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.eq (quaternary lessStep r p a b) (nextDigit u v r)) := by
  let bitA := bitT a (lenT p); let bitB := bitT b (lenT p)
  have he := eq_trans_obj (eqBit_congr_source bitA bitB _ _ ha hb) (weak0 (eqBit_ground_source u v))
  have helper (z : Bool) {Δ : List (Form n)}
    (h1 : Derives Δ (.eq (eqBitT bitA bitB) (cv (u==v))))
    (h2 : Derives Δ (.eq bitB (cv v))) (h3 : Derives Δ (.eq r (cv z))) :
      Derives Δ (.eq (quaternary lessStep r p a b) (nextDigit u v r)) := by
    have hc := choose_congr _ _ _ _ _ _ h1 h3 h2
    have hg : Derives Δ (.eq (chooseT (cv (u==v)) (cv z) (cv v)) (cv (if u==v then z else v))) := weak0 (choose_ground (u==v) z v)
    have hn : cv (if u==v then z else v) = (nextDigit u v (cv z) : Term n) := by cases u <;> cases v <;> rfl
    rw [hn] at hg
    exact eq_trans_obj (weak0 (lessStep_formula r p a b)) (eq_trans_obj hc (eq_trans_obj hg (nextDigit_congr u v _ _ (eq_symm_object h3))))
  apply Derives.orE hr
  · exact helper false (Derives.weak (by intro q hq; simp [hq]) he) (Derives.weak (by intro q hq; simp [hq]) hb) (Derives.hyp (by simp [cv]))
  · exact helper true (Derives.weak (by intro q hq; simp [hq]) he) (Derives.weak (by intro q hq; simp [hq]) hb) (Derives.hyp (by simp [cv]))

#print axioms lex_transport
#print axioms bit_digit_source
#print axioms xor_ground_source
#print axioms eqBit_ground_source
#print axioms eqBit_congr_source
#print axioms lessStep_formula
#print axioms lessStep_digit_result
#print axioms digit_strict_source
#print axioms strict_reverse_impossible
#print axioms digit_same_eq
#print axioms digit_same_strict
#print axioms tri_source
#print axioms lex_reverse_false
#print axioms lex_eq_flag
#print axioms lex_digit_eq_fwd
#print axioms lex_digit_eq_back
#print axioms lex_digit_fwd
#print axioms lex_digit_back
#print axioms all_msp_carry_source
#print axioms even_bit_source
#print axioms odd_bit_source
#print axioms even_odd_contradiction
#print axioms digit_eq_tails
#print axioms digit_carry_tails
#print axioms carry_digit_branch
#print axioms msp_carry_source
#print axioms primitive_strict_succ
#print axioms double_mono_source
#print axioms double_margin_source
#print axioms double_inj_source
#print axioms zeroLe_source
#print axioms anti_source
#print axioms orderTrans_source
#print axioms historical_mulClosure_source
#print axioms discrete_source
#print axioms shift_source
#print axioms primitive_succ_split
#print axioms mono_source
#print axioms refl_source
#print axioms total_source
#print axioms succ_inj_source
end
end D2090
