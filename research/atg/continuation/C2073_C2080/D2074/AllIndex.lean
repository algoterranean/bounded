import GoalPIND
namespace D2074
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066
noncomputable section

-- Receipt contexts [scan prefix, paid query prefix, unchanged original fields].
def param {r : Nat} (j : Fin r) : Term (r+2) := .var j.succ.succ
def idxCode {r : Nat} (f : Code (r+1)) (i : Term (r+2)) : Term (r+2) :=
  .app f (Fin.cases i param)
def rowCode {r : Nat} (g : Code (r+1)) (q : Term (r+2)) : Term (r+2) := idxCode g (lenT q)
def qvar {r : Nat} : Term (r+2) := .var 1
def yvar {r : Nat} : Term (r+2) := .var 0
def hvar {r : Nat} : Term (r+2) := ms yvar one

def passAt {r : Nat} (f : Code (r+1)) (y : Term (r+2)) : Form (r+2) := .eq (idxCode f y) C1
def innerAt {r : Nat} (y : Term (r+2)) : Form (r+2) := .eq (lessT (lenT qvar) (lenT y)) C1
def localAt {r : Nat} (g1 g2 : Code (r+1)) (q : Term (r+2)) : Form (r+2) :=
  .and (.eq (rowCode g1 q) C1) (.eq (rowCode g2 q) C1)
def invAt {r : Nat} (f g1 g2 : Code (r+1)) (y : Term (r+2)) : Form (r+2) :=
  .imp (.and (passAt f y) (innerAt y)) (localAt g1 g2 qvar)
def halfAt {r : Nat} (f g1 g2 : Code (r+1)) : Form (r+2) :=
  .imp (.and (.not (.eq yvar C0)) (passAt f yvar)) (.and (passAt f hvar) (localAt g1 g2 hvar))

def invOpen {r : Nat} (f g1 g2 : Code (r+1)) : OpenFormula (r+2) :=
  .imp (.and (.eq (idxCode f yvar) C1) (.eq (lessT (lenT qvar) (lenT yvar)) C1))
    (.and (.eq (rowCode g1 qvar) C1) (.eq (rowCode g2 qvar) C1))

theorem inv_embed {r : Nat} (f g1 g2 : Code (r+1)) : embedOpen (invOpen f g1 g2) = invAt f g1 g2 yvar := rfl

-- Equality of two actual indices implies equality of the row-term output
-- under identical width/base/count/row/cap arguments, in object syntax.
theorem idx_congr {r : Nat} {Γ : List (Form (r+2))} (f : Code (r+1)) (a b : Term (r+2))
    (he : Derives Γ (.eq a b)) : Derives Γ (.eq (idxCode f a) (idxCode f b)) := by
  let p : Form (r+3) := .eq (weaken (idxCode f a)) (.app f (Fin.cases (.var 0) (fun j=>weaken (param j))))
  have hr (t : Term (r+2)) : instanceOf p t = .eq (idxCode f a) (idxCode f t) := by
    unfold p instanceOf subst; rw [subst_weaken_term]
    congr 1
    unfold idxCode
    change Term.app f _ = Term.app f _
    congr; funext j; cases j using Fin.cases with
    | zero => rfl
    | succ j => exact subst_weaken_term t (param j)
  rw [←hr b]
  apply Derives.eqReplace p a b he
  rw [hr a]; exact Derives.eqRefl _

theorem local_transport {r : Nat} {Γ : List (Form (r+2))} (g1 g2 : Code (r+1)) (q t : Term (r+2))
    (he : Derives Γ (.eq (lenT q) (lenT t))) (ht : Derives Γ (localAt g1 g2 t)) :
    Derives Γ (localAt g1 g2 q) :=
  Derives.andI (eq_trans_obj (idx_congr g1 _ _ he) (Derives.andL ht)) (eq_trans_obj (idx_congr g2 _ _ he) (Derives.andR ht))

-- Actual bounded index induction's base, conditional only on the specific
-- original formed comparator zero equation (no semantic truth rule).
theorem inv_zero {r : Nat} (f g1 g2 : Code (r+1)) (hz : Derives [] lessZero) :
    Derives [] (invAt f g1 g2 C0) := by
  apply Derives.impI
  have h : Derives [.and (passAt f C0) (innerAt C0)] (.and (passAt f C0) (innerAt C0)) := Derives.hyp (by simp)
  exact Derives.falseE (less_zero_index hz qvar (Derives.andR h))

-- Exact actual all-index halving proof from the two specifically isolated
-- object comparator facts and an actual proof of the scan half-descent.
theorem inv_halving {r : Nat} (f g1 g2 : Code (r+1))
    (hz : Derives [] lessZero) (hs : Derives [] lessSucc) (hd : Derives [] (halfAt f g1 g2)) :
    Derives [] (.imp (invAt f g1 g2 hvar) (invAt f g1 g2 yvar)) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form (r+2)) := [.and (passAt f yvar) (innerAt yvar),invAt f g1 g2 hvar]
  have hi : Derives Γ (invAt f g1 g2 hvar) := Derives.hyp (by simp [Γ])
  have ha : Derives Γ (.and (passAt f yvar) (innerAt yvar)) := Derives.hyp (by simp [Γ])
  have hp := Derives.andL ha
  have hidx := Derives.andR ha
  apply Derives.orE (Derives.weak (by simp) (em_obj (.eq (yvar : Term (r+2)) C0)))
  · let Δ := (.eq (yvar : Term (r+2)) C0)::Γ
    have he : Derives Δ (.eq yvar C0) := Derives.hyp (by simp [Δ])
    have hl := unary_congr_obj .len _ _ he
    have hc := binary_congr_right lessCode (lenT (qvar : Term (r+2))) (lenT yvar) (lenT C0) hl
    have hb : Derives Δ (.eq (lessT (lenT (qvar : Term (r+2))) (lenT C0)) C1) :=
      eq_trans_obj (eq_symm_object hc) (wcons _ hidx)
    exact Derives.falseE (less_zero_index hz qvar hb)
  · let Δ := (.not (.eq (yvar : Term (r+2)) C0))::Γ
    have hn : Derives Δ (.not (.eq yvar C0)) := Derives.hyp (by simp [Δ])
    have hhalf : Derives Δ (.and (passAt f hvar) (localAt g1 g2 hvar)) :=
      Derives.impE (Derives.weak (by simp) hd) (Derives.andI hn (wcons _ hp))
    have hsplit : Derives Δ (.or (innerAt hvar) (.eq (lenT qvar) (lenT hvar))) :=
      by simpa only [msT_eq,hvar,innerAt] using index_split hs qvar yvar hn (wcons _ hidx)
    apply Derives.orE hsplit
    · have hq : Derives (innerAt hvar::Δ) (innerAt hvar) := Derives.hyp (by simp)
      exact Derives.impE (wcons _ (wcons _ hi)) (Derives.andI (wcons _ (Derives.andL hhalf)) hq)
    · have hq : Derives (.eq (lenT qvar) (lenT hvar)::Δ) (.eq (lenT qvar) (lenT hvar)) := Derives.hyp (by simp)
      exact local_transport g1 g2 _ _ hq (wcons _ (Derives.andR hhalf))

-- Actual prefix substitution lemma verifies the PIND-parent syntax exactly.
theorem sub_idx_first {r : Nat} (f : Code (r+1)) (t a : Term (r+2)) :
    substTerm (changeFirst t) (idxCode f a) = idxCode f (substTerm (changeFirst t) a) := by
  unfold idxCode
  change Term.app f _ = Term.app f _
  congr; funext j; cases j using Fin.cases <;> rfl

theorem parent_inv_exact {r : Nat} (f g1 g2 : Code (r+1)) :
    pindParent (invOpen f g1 g2) = invAt f g1 g2 hvar := by
  unfold pindParent invOpen invAt passAt innerAt localAt rowCode
  change subst (changeFirst hvar) _ = _
  simp only [embedOpen,subst,sub_idx_first,subst_const_one,lessT,subst_binary,subst_lenT]
  rfl

theorem base_inv_exact {r : Nat} (f g1 g2 : Code (r+1)) :
    pindBase (invOpen f g1 g2) = subst (plug (z : Term (r+1))) (invAt f g1 g2 C0) := by
  unfold pindBase instanceOf invOpen invAt passAt innerAt localAt rowCode
  simp only [embedOpen,subst]
  have he : substTerm (plug (z : Term (r+1))) (idxCode f yvar) = substTerm (plug (z : Term (r+1))) (idxCode f C0) := by
    unfold idxCode
    change Term.app f _ = Term.app f _
    congr; funext j; cases j using Fin.cases with
    | zero => exact (subst_const_zero _).symm
    | succ j => rfl
  rw [he]
  have hl : substTerm (plug (z : Term (r+1))) (lessT (lenT qvar) (lenT yvar)) =
      substTerm (plug (z : Term (r+1))) (lessT (lenT qvar) (lenT C0)) := by
    simp only [lessT,subst_binary,subst_lenT,subst_const_zero]; rfl
  rw [hl]

-- Complete actual global all-index object-PIND proof conditional on the two
-- exact comparator object proofs and actual half-descent (already proved).
theorem all_paid_indices {r : Nat} (f g1 g2 : Code (r+1))
    (hz : Derives [] lessZero) (hs : Derives [] lessSucc) (hd : Derives [] (halfAt f g1 g2)) :
    Derives [] (.all (embedOpen (invOpen f g1 g2))) := by
  have hb : Derives [] (pindBase (invOpen f g1 g2)) := by
    rw [base_inv_exact]
    exact Derives.sub (plug z) (inv_zero f g1 g2 hz)
  have hi : Derives [] (.all (.imp (pindParent (invOpen f g1 g2)) (embedOpen (invOpen f g1 g2)))) := by
    apply Derives.allI
    rw [parent_inv_exact,inv_embed]
    exact inv_halving f g1 g2 hz hs hd
  exact Derives.impE (Derives.impE (Derives.ax (Ax.induction (invOpen f g1 g2))) hb) hi

-- Concrete factor Code for the original checker (the argument 0 is row
-- index, remaining fields exactly those of the proof or goal receipt).
def pIdx1 : Code 6 := .compose (proofFactorsAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).1
def pIdx2 : Code 6 := .compose (proofFactorsAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).2
def gIdx1 : Code 5 := .compose (goalFactorsAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).1
def gIdx2 : Code 5 := .compose (goalFactorsAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).2

-- Actual composition equations for row factor Code: exact same terms at
-- actual row index and original physical receipt parameters.
theorem pIdx1_def (i : Term 7) : Derives [] (.eq (idxCode pIdx1 i)
    (proofFactorsAt i (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).1) := by
  let t := (proofFactorsAt (.var 0 : Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).1
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  let s : Sub 6 7 := Fin.cases i param
  have hs := Derives.sub s ha
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,idxCode,pIdx1,t,s,proofAt_subst1,substTerm,param] using hs

theorem pIdx2_def (i : Term 7) : Derives [] (.eq (idxCode pIdx2 i)
    (proofFactorsAt i (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).2) := by
  let t := (proofFactorsAt (.var 0 : Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).2
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  let s : Sub 6 7 := Fin.cases i param
  have hs := Derives.sub s ha
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,idxCode,pIdx2,t,s,proofAt_subst2,substTerm,param] using hs

theorem gIdx1_def (i : Term 6) : Derives [] (.eq (idxCode gIdx1 i)
    (goalFactorsAt i (.var 2) (.var 3) (.var 4) (.var 5)).1) := by
  let t := (goalFactorsAt (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4)).1
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  let s : Sub 5 6 := Fin.cases i param
  have hs := Derives.sub s ha
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,idxCode,gIdx1,t,s,goalAt_subst1,substTerm,param] using hs

theorem gIdx2_def (i : Term 6) : Derives [] (.eq (idxCode gIdx2 i)
    (goalFactorsAt i (.var 2) (.var 3) (.var 4) (.var 5)).2) := by
  let t := (goalFactorsAt (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4)).2
  have ha : Derives [] (embedOpen (termAxiom t)) := Derives.ax (Ax.term t)
  let s : Sub 5 6 := Fin.cases i param
  have hs := Derives.sub s ha
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,idxCode,gIdx2,t,s,goalAt_subst2,substTerm,param] using hs

-- The original proof/goal local factor terms after parent substitution are
-- exactly the corresponding index-factor expressions.
theorem proofLocal1_idx : proofLocal1 = (proofFactorsAt (lenT (.var 0 : Term 6)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).1 := by
  unfold proofLocal1
  rw [proof_factors_idx,proofAt_subst1,subst_lenT]
  rfl
theorem proofLocal2_idx : proofLocal2 = (proofFactorsAt (lenT (.var 0 : Term 6)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).2 := by
  unfold proofLocal2
  rw [proof_factors_idx,proofAt_subst2,subst_lenT]
  rfl
theorem goalLocal1_idx : goalLocal1 = (goalFactorsAt (lenT (.var 0 : Term 5)) (.var 1) (.var 2) (.var 3) (.var 4)).1 := by
  unfold goalLocal1
  rw [goal_factors_idx,goalAt_subst1,subst_lenT]
  rfl
theorem goalLocal2_idx : goalLocal2 = (goalFactorsAt (lenT (.var 0 : Term 5)) (.var 1) (.var 2) (.var 3) (.var 4)).2 := by
  unfold goalLocal2
  rw [goal_factors_idx,goalAt_subst2,subst_lenT]
  rfl

theorem shift_idx {r : Nat} (f : Code (r+1)) (a : Term (r+1)) :
    substTerm (Fin.cases (yvar : Term (r+2)) param) (appY f a) =
      idxCode f (substTerm (Fin.cases (yvar : Term (r+2)) param) a) := by
  unfold appY idxCode
  change Term.app f _ = Term.app f _
  congr; funext j; cases j using Fin.cases <;> rfl

theorem proof_half_exact : Derives [] (halfAt proofScan pIdx1 pIdx2) := by
  let s : Sub 6 7 := Fin.cases yvar param
  have h := Derives.sub s proof_half_one
  have hi : Derives [] (.imp (.and (.not (.eq (yvar : Term 7) C0)) (passAt proofScan yvar))
      (.and (passAt proofScan hvar)
        (.and (.eq (proofFactorsAt (lenT hvar) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).1 C1)
              (.eq (proofFactorsAt (lenT hvar) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).2 C1)))) := by
    have ht : substTerm s (ms (.var 0 : Term 6) one) = (hvar : Term 7) := by
      unfold hvar
      rw [←msT_eq]
      change substTerm s (mspT (.var 0) C1) = ms yvar one
      rw [←msT_eq]; simp only [mspT,subst_binary,subst_const_one,substTerm,s]; rfl
    have hfirst (a : Term 6) : substTerm s (appY proofScan a) = idxCode proofScan (substTerm s a) := shift_idx _ _
    have hzero : substTerm s z = (C0 : Term 7) := subst_const_zero s
    have h0 : substTerm s (.var 0 : Term 6) = (yvar : Term 7) := rfl
    have hp0 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 0 : Term 6)) = (hvar : Term 7) := ht
    have hp1 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 1 : Term 6)) = (.var 2 : Term 7) := rfl
    have hp2 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 2 : Term 6)) = (.var 3 : Term 7) := rfl
    have hp3 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 3 : Term 6)) = (.var 4 : Term 7) := rfl
    have hp4 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 4 : Term 6)) = (.var 5 : Term 7) := rfl
    have hp5 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 5 : Term 6)) = (.var 6 : Term 7) := rfl
    simpa only [List.map_nil,proofDesc,proofPrior,subst,hzero,subst_const_one,subst_appY_first,
      proofLocal1_idx,proofLocal2_idx,proofAt_subst1,proofAt_subst2,subst_lenT,hfirst,h0,hp0,hp1,hp2,hp3,hp4,hp5,passAt] using h
  apply Derives.impI
  have hp : Derives [.and (.not (.eq (yvar : Term 7) C0)) (passAt proofScan yvar)]
      (.and (.not (.eq yvar C0)) (passAt proofScan yvar)) := Derives.hyp (by simp)
  have hd := Derives.impE (Derives.weak (by simp) hi) hp
  exact Derives.andI (Derives.andL hd) (Derives.andI
    (eq_trans_obj (Derives.weak (by simp) (pIdx1_def (lenT hvar))) (Derives.andL (Derives.andR hd)))
    (eq_trans_obj (Derives.weak (by simp) (pIdx2_def (lenT hvar))) (Derives.andR (Derives.andR hd))))

theorem goal_half_exact : Derives [] (halfAt goalScan gIdx1 gIdx2) := by
  let s : Sub 5 6 := Fin.cases yvar param
  have h := Derives.sub s goal_half_one
  have hi : Derives [] (.imp (.and (.not (.eq (yvar : Term 6) C0)) (passAt goalScan yvar))
      (.and (passAt goalScan hvar)
        (.and (.eq (goalFactorsAt (lenT hvar) (.var 2) (.var 3) (.var 4) (.var 5)).1 C1)
              (.eq (goalFactorsAt (lenT hvar) (.var 2) (.var 3) (.var 4) (.var 5)).2 C1)))) := by
    have ht : substTerm s (ms (.var 0 : Term 5) one) = (hvar : Term 6) := by
      unfold hvar
      rw [←msT_eq]
      change substTerm s (mspT (.var 0) C1) = ms yvar one
      rw [←msT_eq]; simp only [mspT,subst_binary,subst_const_one,substTerm,s]; rfl
    have hfirst (a : Term 5) : substTerm s (appY goalScan a) = idxCode goalScan (substTerm s a) := shift_idx _ _
    have hzero : substTerm s z = (C0 : Term 6) := subst_const_zero s
    have h0 : substTerm s (.var 0 : Term 5) = (yvar : Term 6) := rfl
    have hp0 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 0 : Term 5)) = (hvar : Term 6) := ht
    have hp1 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 1 : Term 5)) = (.var 2 : Term 6) := rfl
    have hp2 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 2 : Term 5)) = (.var 3 : Term 6) := rfl
    have hp3 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 3 : Term 5)) = (.var 4 : Term 6) := rfl
    have hp4 : substTerm s (substTerm (changeFirst (ms (.var 0) one)) (.var 4 : Term 5)) = (.var 5 : Term 6) := rfl
    simpa only [List.map_nil,goalDesc,goalPrior,subst,hzero,subst_const_one,subst_appY_first,
      goalLocal1_idx,goalLocal2_idx,goalAt_subst1,goalAt_subst2,subst_lenT,hfirst,h0,hp0,hp1,hp2,hp3,hp4,passAt] using h
  apply Derives.impI
  have hp : Derives [.and (.not (.eq (yvar : Term 6) C0)) (passAt goalScan yvar)]
      (.and (.not (.eq yvar C0)) (passAt goalScan yvar)) := Derives.hyp (by simp)
  have hd := Derives.impE (Derives.weak (by simp) hi) hp
  exact Derives.andI (Derives.andL hd) (Derives.andI
    (eq_trans_obj (Derives.weak (by simp) (gIdx1_def (lenT hvar))) (Derives.andL (Derives.andR hd)))
    (eq_trans_obj (Derives.weak (by simp) (gIdx2_def (lenT hvar))) (Derives.andR (Derives.andR hd))))

theorem proof_all_paid_indices (hz : Derives [] lessZero) (hs : Derives [] lessSucc) :
    Derives [] (.all (embedOpen (invOpen proofScan pIdx1 pIdx2))) :=
  all_paid_indices proofScan pIdx1 pIdx2 hz hs proof_half_exact

theorem goal_all_paid_indices (hz : Derives [] lessZero) (hs : Derives [] lessSucc) :
    Derives [] (.all (embedOpen (invOpen goalScan gIdx1 gIdx2))) :=
  all_paid_indices goalScan gIdx1 gIdx2 hz hs goal_half_exact

-- Actual base arithmetic consequence: no successor equals zero; proof uses
-- only the genuine historical successor-order axiom and 0<=term.
theorem succ_ne_zero_obj {n : Nat} (a : Term n) : Derives [] (.not (.eq (succT a) C0)) := by
  apply Derives.notI
  have he : Derives [.eq (succT a) C0] (.eq (succT a) C0) := Derives.hyp (by simp)
  have hz : Derives [.eq (succT a) C0] (.le C0 a) := Derives.weak (by simp) (zero_le_term a)
  have h := replace_le_left (eq_symm_object he) hz
  have hh := Derives.impE (Derives.andL (Derives.weak (by simp) (succ_order_obj a a))) h
  exact Derives.notE (Derives.andR hh) (Derives.eqRefl a)

-- Specific missing arithmetic cancellation (not admitted): 2*a=0 -> a=0.
def twoCancel : Form 1 := .imp (.eq (mulT C2 (.var 0)) C0) (.eq (.var 0) C0)

theorem subst_c2_here {n m : Nat} (s : Sub n m) : substTerm s (C2 : Term n) = (C2 : Term m) := subst_c2 s

theorem two_cancel_at {n : Nat} {Γ : List (Form n)} (hc : Derives [] twoCancel) (a : Term n)
    (h : Derives Γ (.eq (mulT C2 a) C0)) : Derives Γ (.eq a C0) := by
  have hs := Derives.sub (fun _=>a) hc
  have hr : Derives [] (.imp (.eq (mulT C2 a) C0) (.eq a C0)) := by
    simpa only [List.map_nil,twoCancel,subst,mulT,subst_binary,subst_c2_here,subst_const_zero,substTerm] using hs
  exact Derives.impE (Derives.weak (by simp) hr) h

-- Historical msp parity equation at arbitrary paid/unpaid index, as an
-- object disjunction, without assuming the standard evaluator theorem.
theorem msp_parity_obj {n : Nat} (a i : Term n) : Derives [] (.or
    (.eq (mspT a i) (mulT C2 (mspT a (succT i))))
    (.eq (mspT a i) (succT (mulT C2 (mspT a (succT i)))))) := by
  have h : Derives [] (embedOpen (.or (.eq (ms x y) (mul two (ms x (succ y))))
      (.eq (ms x y) (succ (mul two (ms x (succ y))))))) := Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.or (.eq (mspT x y) (mulT C2 (mspT x (succT y))))
      (.eq (mspT x y) (succT (mulT C2 (mspT x (succT y)))))) := by
    simp only [msT_eq,mulT_eq]; exact h
  let s : Sub 2 n := Fin.cases a (fun _=>i)
  have h0 : s 0=a := rfl
  have h1 : s 1=i := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,subst,subst_succT,mulT,mspT,subst_binary,subst_c2_here,substTerm,x,y,h0,h1] using hs

-- Zero-shift propagation follows from one small arithmetic cancellation,
-- using the actual parity axiom and the proved no-successor-zero fact.
theorem msp_zero_next {n : Nat} {Γ : List (Form n)} (hc : Derives [] twoCancel) (i : Term n)
    (hz : Derives Γ (.eq (mspT C0 i) C0)) : Derives Γ (.eq (mspT C0 (succT i)) C0) := by
  have hp := msp_parity_obj (C0 : Term n) i
  apply Derives.orE (Derives.weak (by simp) hp)
  · let G := (.eq (mspT C0 i) (mulT C2 (mspT C0 (succT i))))::Γ
    have he : Derives G (.eq (mspT C0 i) (mulT C2 (mspT C0 (succT i)))) := Derives.hyp (by simp [G])
    exact two_cancel_at hc _ (eq_trans_obj (eq_symm_object he) (wcons _ hz))
  · let G := (.eq (mspT C0 i) (succT (mulT C2 (mspT C0 (succT i)))))::Γ
    have he : Derives G (.eq (mspT C0 i) (succT (mulT C2 (mspT C0 (succT i))))) := Derives.hyp (by simp [G])
    have hbad := eq_trans_obj (eq_symm_object he) (wcons _ hz)
    exact Derives.falseE (Derives.notE (Derives.weak (by simp) (succ_ne_zero_obj _)) hbad)

-- Paid index word y, not unrestricted numerical exponent or index loop.
def paidMspZero : OpenFormula 1 := .eq (mspT C0 (lenT (.var 0))) C0

theorem paid_msp_base : Derives [] (pindBase paidMspZero) := by
  have h : Derives [] (.eq (mspT (C0:Term 0) (lenT C0)) C0) :=
    eq_trans_obj (binary_congr_right .msp _ _ _ len_zero_obj) (msp_zero_obj C0)
  simpa only [pindBase,instanceOf,paidMspZero,embedOpen,subst,mspT,subst_binary,subst_const_zero,subst_lenT,substTerm,plug] using h

theorem paid_msp_step (hc : Derives [] twoCancel) :
    Derives [] (.all (.imp (pindParent paidMspZero) (embedOpen paidMspZero))) := by
  apply Derives.allI
  have he : pindParent paidMspZero = .eq (mspT C0 (lenT (ms (.var 0) one))) C0 := by
    unfold pindParent paidMspZero
    simp only [embedOpen,subst,mspT,subst_binary,subst_const_zero,subst_lenT,substTerm]
    rfl
  rw [he]
  apply Derives.impI
  let y : Term 1 := .var 0
  let t := ms y one
  let Γ : List (Form 1) := [.eq (mspT C0 (lenT t)) C0]
  have ht : Derives Γ (.eq (mspT C0 (lenT t)) C0) := Derives.hyp (by simp [Γ])
  apply Derives.orE (Derives.weak (by simp) (em_obj (.eq y C0)))
  · let Δ := (.eq y C0)::Γ
    have hy : Derives Δ (.eq y C0) := Derives.hyp (by simp [Δ])
    have hl := unary_congr_obj .len _ _ hy
    have h1 := binary_congr_right .msp C0 _ _ hl
    have h2 : Derives Δ (.eq (mspT C0 (lenT C0)) C0) := eq_trans_obj (Derives.weak (by simp) (binary_congr_right .msp C0 _ _ (len_zero_obj (n:=1))))
      (Derives.weak (by simp) (msp_zero_obj (C0:Term 1)))
    exact eq_trans_obj h1 h2
  · let Δ := (.not (.eq y C0))::Γ
    have hn : Derives Δ (.not (.eq y C0)) := Derives.hyp (by simp [Δ])
    have hl : Derives Δ (.eq (lenT y) (succT (lenT t))) := by
      simpa only [msT_eq] using Derives.impE (Derives.weak (by simp) (len_half_obj y)) hn
    have hh : Derives Δ (.eq (mspT C0 (succT (lenT t))) C0) := msp_zero_next hc _ (wcons _ ht)
    exact eq_trans_obj (binary_congr_right .msp C0 _ _ hl) hh

theorem paid_msp_zero (hc : Derives [] twoCancel) : Derives [] (.all (embedOpen paidMspZero)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction paidMspZero)) paid_msp_base) (paid_msp_step hc)

#print axioms succ_ne_zero_obj
#print axioms two_cancel_at
#print axioms msp_parity_obj
#print axioms msp_zero_next
#print axioms paid_msp_base
#print axioms paid_msp_step
#print axioms paid_msp_zero
#print axioms pIdx1_def
#print axioms pIdx2_def
#print axioms gIdx1_def
#print axioms gIdx2_def
#print axioms proofLocal1_idx
#print axioms proofLocal2_idx
#print axioms goalLocal1_idx
#print axioms goalLocal2_idx
#print axioms shift_idx
#print axioms proof_half_exact
#print axioms goal_half_exact
#print axioms proof_all_paid_indices
#print axioms goal_all_paid_indices
#print axioms idx_congr
#print axioms local_transport
#print axioms inv_zero
#print axioms inv_halving
#print axioms parent_inv_exact
#print axioms base_inv_exact
#print axioms all_paid_indices
end
end D2074
