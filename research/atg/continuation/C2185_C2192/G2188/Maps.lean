import Walk
namespace G2188Maps
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 R2169 R2177 G2188Walk
noncomputable section
set_option maxHeartbeats 8000000

-- Raw coordinate mask is an explicit represented word.  y is the
-- width carrier, so leading zero mask bits are not dropped.
def projectBody {n:Nat} (z y mask w:Term n):Term n :=
 chooseT (bitT mask (lenT y)) (appendT z (bitT w (lenT y))) z
def projectStep : Code 7 := .compose (projectBody (.var 0) (.var 1) (.var 2) (.var 3))
def projectT {n:Nat}(y mask w C:Term n):Term n := walkT projectStep y mask w C0 C1 C
def rankT {n:Nat}(y mask C:Term n):Term n := indexZ (projectT y mask C0 C)
def liftBit {n:Nat}(y mask w C:Term n):Term n :=
 chooseT (bitT mask (lenT y)) (bitT w (rankT y mask C)) C0
def liftBody {n:Nat}(z y mask w C:Term n):Term n := appendT z (liftBit y mask w C)
def liftStep : Code 7 := .compose (liftBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 6))
def liftT {n:Nat}(y mask w C:Term n):Term n := walkT liftStep y mask w C0 C1 C

-- Exact simultaneous actual formed term substitutions.
theorem subst_projectBody {n m:Nat}(s:Sub n m)(z y p b:Term n):
 substTerm s (projectBody z y p b)=projectBody (substTerm s z) (substTerm s y) (substTerm s p) (substTerm s b) := by
 unfold projectBody chooseT bitT appendT lenT negT mulT addT mspT
 simp only[subst_unary,subst_binary,subst_succT,substTerm]
theorem project_expand {n:Nat}(z y p b T a C:Term n):
 Derives [] (.eq (stepT projectStep z y p b T a C) (projectBody z y p b)) := by
 let s:Sub 7 n:=args7 z y p b T a C
 let body:Term 7:=projectBody (.var 0) (.var 1) (.var 2) (.var 3)
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=projectBody z y p b:=by rw[show body=projectBody (.var 0) (.var 1) (.var 2) (.var 3) by rfl,subst_projectBody];rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,stepT,projectStep,body,s] using ht
theorem subst_projectT {n m:Nat}(s:Sub n m)(y p b C:Term n):
 substTerm s (projectT y p b C)=projectT (substTerm s y) (substTerm s p) (substTerm s b) (substTerm s C) := by
 unfold projectT walkT
 rw[substTerm,subst_args6]
 simp only[subst_const_zero,subst_const_one]
theorem subst_rankT {n m:Nat}(s:Sub n m)(y p C:Term n):
 substTerm s (rankT y p C)=rankT (substTerm s y) (substTerm s p) (substTerm s C) := by
 unfold rankT indexZ
 simp only[subst_unary,subst_binary,subst_projectT,subst_const_zero,subst_const_one,lenT,mspT]
theorem subst_liftBody {n m:Nat}(s:Sub n m)(z y p b C:Term n):
 substTerm s (liftBody z y p b C)=liftBody (substTerm s z) (substTerm s y) (substTerm s p) (substTerm s b) (substTerm s C) := by
 unfold liftBody liftBit chooseT bitT appendT negT mulT addT mspT
 simp only[subst_binary,subst_unary,subst_rankT,subst_const_zero,subst_succT,lenT]
theorem lift_expand {n:Nat}(z y p b T a C:Term n):
 Derives [] (.eq (stepT liftStep z y p b T a C) (liftBody z y p b C)) := by
 let s:Sub 7 n:=args7 z y p b T a C
 let body:Term 7:=liftBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 6)
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=liftBody z y p b C:=by rw[show body=liftBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 6) by rfl,subst_liftBody];rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,stepT,liftStep,body,s] using ht

theorem project_keep {n:Nat}{Γ:List (Form n)}(z y p b T a C:Term n)
 (h:Derives Γ (.eq (bitT p (lenT y)) C0)):
 Derives Γ (.eq (stepT projectStep z y p b T a C) z) :=
 eq_trans_obj (weak0 (project_expand z y p b T a C))
  (choose_numeric_from false _ _ _ h)
theorem project_take {n:Nat}{Γ:List (Form n)}(z y p b T a C:Term n)
 (h:Derives Γ (.eq (bitT p (lenT y)) C1)):
 Derives Γ (.eq (stepT projectStep z y p b T a C) (appendT z (bitT b (lenT y)))) :=
 eq_trans_obj (weak0 (project_expand z y p b T a C))
  (choose_numeric_from true _ _ _ h)
theorem liftBit_boolean {n:Nat}(y p b C:Term n):Derives [] (boolForm (liftBit y p b C)) := by
 apply Derives.orE (bit_boolean (mspT p (lenT y)))
 · have h:Derives [.eq (bitT p (lenT y)) C0] (.eq (bitT p (lenT y)) C0):=Derives.hyp (by simp)
   exact Derives.orL (choose_numeric_from false _ _ _ h)
 · have h:Derives [.eq (bitT p (lenT y)) C1] (.eq (bitT p (lenT y)) C1):=Derives.hyp (by simp)
   have he:Derives [.eq (bitT p (lenT y)) C1] (.eq (liftBit y p b C) (bitT b (rankT y p C))):=choose_numeric_from true _ _ _ h
   apply Derives.orE (weak0 (bit_boolean (mspT b (rankT y p C))))
   · exact Derives.orL (eq_trans_obj (wcons _ he) (Derives.hyp (by simp[bitT])))
   · exact Derives.orR (eq_trans_obj (wcons _ he) (Derives.hyp (by simp[bitT])))

-- General marked append facts from the original R2145 actual term.
theorem append_marked_facts {n:Nat}(z e:Term n)(hb:Derives [] (boolForm e)):
 Derives [] (.imp (.not (.eq z C0))
  (.and (.not (.eq (appendT z e) C0))
   (.and (.eq (lenT (appendT z e)) (succT (lenT z)))
    (.eq (bitT (appendT z e) (indexZ z)) e)))) := by
 apply Derives.impI
 let H:Form n:=.not (.eq z C0)
 have h:Derives [H] H:=Derives.hyp (by simp)
 have helper(v:Bool)(he:Derives (.eq e (cv v)::[H]) (.eq e (cv v))):
   Derives (.eq e (cv v)::[H]) (.and (.not (.eq (appendT z e) C0))
    (.and (.eq (lenT (appendT z e)) (succT (lenT z))) (.eq (bitT (appendT z e) (indexZ z)) e))) := by
   have hx:=append_bit_congr z e _ he
   have hl:=eq_trans_obj (unary_congr_obj .len _ _ hx) (append_length z v (wcons _ h))
   have hbit:=eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (indexZ z) hx))
    (eq_trans_obj (append_new_bit z v (wcons _ h)) (eq_symm_object he))
   have hn:Derives (.eq e (cv v)::[H]) (.not (.eq (appendT z e) C0)):=by
    apply Derives.notI
    have hz:Derives (.eq (appendT z e) C0::.eq e (cv v)::[H]) (.eq (appendT z e) C0):=Derives.hyp (by simp)
    have hlen:=eq_trans_obj (eq_symm_object (wcons _ hl))
      (eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj))
    exact Derives.notE (weak0 (succ_ne_zero_obj (lenT z))) hlen
   exact Derives.andI hn (Derives.andI hl hbit)
 apply Derives.orE (weak0 hb)
 · exact helper false (Derives.hyp (by simp[cv]))
 · exact helper true (Derives.hyp (by simp[cv]))

def StepGood (H:Code 7):Prop :=
 ∀ (n:Nat)(z y p b T a C:Term n),
 Derives [] (.imp (.not (.eq z C0)) (.and (.not (.eq (stepT H z y p b T a C) C0))
  (.le (lenT (stepT H z y p b T a C)) (succT (lenT z)))))
theorem project_stepGood:StepGood projectStep := by
 intro n z y p b T a C
 apply Derives.impI
 let X:Form n:=.not (.eq z C0)
 have h:Derives [X] X:=Derives.hyp (by simp)
 apply Derives.orE (weak0 (bit_boolean (mspT p (lenT y))))
 · have he:Derives [.eq (bitT p (lenT y)) C0,X] (.eq (bitT p (lenT y)) C0):=Derives.hyp (by simp)
   have hh:=project_keep z y p b T a C he
   exact Derives.andI (nonzero_transport _ _ hh (wcons _ h))
    (replace_le_left (eq_symm_object (unary_congr_obj .len _ _ hh))
      (weak0 (mono_apply _ _ (refl_source (lenT z)))))
 · have he:Derives [.eq (bitT p (lenT y)) C1,X] (.eq (bitT p (lenT y)) C1):=Derives.hyp (by simp)
   have hh:=project_take z y p b T a C he
   have hf:=Derives.impE (weak0 (append_marked_facts z (bitT b (lenT y)) (bit_boolean _))) (wcons (.eq (bitT p (lenT y)) C1) h)
   exact Derives.andI (nonzero_transport _ _ hh (Derives.andL hf))
    (replace_le_left (eq_symm_object (eq_trans_obj (unary_congr_obj .len _ _ hh) (Derives.andL (Derives.andR hf))))
     (weak0 (refl_source _)))
theorem lift_stepGood:StepGood liftStep := by
 intro n z y p b T a C
 apply Derives.impI
 have h:Derives [.not (.eq z C0)] (.not (.eq z C0)):=Derives.hyp (by simp)
 have hf:=Derives.impE (weak0 (append_marked_facts z (liftBit y p b C) (liftBit_boolean y p b C))) h
 have hh:Derives [.not (.eq z C0)] (.eq (stepT liftStep z y p b T a C) (liftBody z y p b C)):=weak0 (lift_expand z y p b T a C)
 exact Derives.andI (nonzero_transport _ _ hh (Derives.andL hf))
  (replace_le_left (eq_symm_object (eq_trans_obj (unary_congr_obj .len _ _ hh) (Derives.andL (Derives.andR hf)))) (weak0 (refl_source _)))

-- A single generic ordinary open-PIND derivation for the actual
-- notation walk, instantiated below by both concrete map steps.
def fitGoal {n:Nat}(H:Code 7)(y p b T a C:Term n):Form n:=
 .and (.not (.eq (walkT H y p b T a C) C0))
      (.le (lenT (walkT H y p b T a C)) (addT (lenT a) (lenT y)))
def fitFormula {n:Nat}(H:Code 7)(y p b T a C:Term n):Form n:=
 .imp (rowFit y a C) (fitGoal H y p b T a C)
theorem fit_base (H:Code 7) {n:Nat}(p b T a C:Term n):Derives [] (fitFormula H C0 p b T a C) := by
 apply Derives.impI
 let X:=rowFit C0 a C
 have h:Derives [X] X:=Derives.hyp (by simp)
 have hl:=eq_trans_obj (binary_congr_right .add (lenT a) _ _ (len_zero_obj)) (add_zero_obj (lenT a))
 have hc:=length_strict_numeric a C (replace_le_left (unary_congr_obj .succ _ _ (weak0 hl)) (Derives.andR h))
 have he:=walk_zero (H:=H) p b T a C hc
 exact Derives.andI (nonzero_transport _ _ he (Derives.andL h))
  (replace_le_right (eq_symm_object (weak0 hl))
    (replace_le_left (eq_symm_object (unary_congr_obj .len _ _ he)) (weak0 (refl_source _))))
theorem fit_transport (H:Code 7) {n:Nat}{Γ:List (Form n)}(y y' p b T a C:Term n)
 (he:Derives Γ (.eq y y'))(h:Derives Γ (fitGoal H y p b T a C)):
 Derives Γ (fitGoal H y' p b T a C) := by
 have hr:=walk_congr (H:=H) y y' p b T a C he
 exact Derives.andI (nonzero_transport _ _ (eq_symm_object hr) (Derives.andL h))
    (replace_le_right (binary_congr_right .add (lenT a) _ _ (unary_congr_obj .len _ _ he))
     (replace_le_left (unary_congr_obj .len _ _ hr) (Derives.andR h)))
theorem fit_half (H:Code 7) (good:StepGood H) {n:Nat}(y p b T a C:Term n):
 Derives [] (.imp (fitFormula H (mspT y C1) p b T a C) (fitFormula H y p b T a C)) := by
 apply Derives.impI;apply Derives.impI
 let v:=mspT y C1
 let Γ:List (Form n):=[rowFit y a C,fitFormula H v p b T a C]
 have h:Derives Γ (rowFit y a C):=Derives.hyp (by simp[Γ])
 have hi:Derives Γ (fitFormula H v p b T a C):=Derives.hyp (by simp[Γ])
 apply Derives.orE (weak0 (em_obj (.eq y C0)))
 · have he:Derives (.eq y C0::Γ) (.eq y C0):=Derives.hyp (by simp)
   have hf:=rowFit_transport y C0 a C he (wcons _ h)
   exact fit_transport H C0 y p b T a C (eq_symm_object he) (Derives.impE (weak0 (fit_base H p b T a C)) hf)
 · let Δ:List (Form n):=.not (.eq y C0)::Γ
   have hn:Derives Δ (.not (.eq y C0)):=Derives.hyp (by simp[Δ])
   have hl:=Derives.impE (weak0 (len_half_obj y)) hn
   have hlen:Derives Δ (.eq (addT (lenT a) (lenT y)) (succT (addT (lenT a) (lenT v)))):=
     eq_trans_obj (binary_congr_right .add (lenT a) _ _ hl) (weak0 (add_succ_obj _ _))
   have hf:=replace_le_left (unary_congr_obj .succ _ _ hlen) (wcons _ (Derives.andR h))
   have hf0:=le_trans _ _ _ (mono_apply _ _ (weak0 (refl_source (succT (addT (lenT a) (lenT v)))))) hf
   have hv:Derives Δ (rowFit v a C):=Derives.andI (wcons _ (Derives.andL h)) hf0
   have hh:=Derives.impE (wcons _ hi) hv
   let z:=walkT H v p b T a C
   let next:=stepT H z v p b T a C
   have gs:=Derives.impE (weak0 (good n z v p b T a C)) (Derives.andL hh)
   have hn0:=le_trans _ _ _ (Derives.andR gs)
     (Derives.impE (Derives.andR (weak0 (shift_source (lenT z) (addT (lenT a) (lenT v))))) (Derives.andR hh))
   have hn1:=replace_le_right (eq_symm_object hlen) hn0
   have hs:=Derives.impE (Derives.andR (weak0 (shift_source (lenT next) (addT (lenT a) (lenT y))))) hn1
   have hc:=length_strict_numeric next C (le_trans _ _ _ hs (wcons _ (Derives.andR h)))
   have hr:=walk_half (H:=H) y p b T a C hn hc
   exact Derives.andI (nonzero_transport _ _ hr (Derives.andL gs))
    (replace_le_left (eq_symm_object (unary_congr_obj .len _ _ hr)) hn1)
def fitOpen (H:Code 7):OpenFormula 6 :=
 .imp (.and (.not (.eq (.var 4) C0)) (.le (succT (addT (lenT (.var 4)) (lenT (.var 0)))) (lenT (.var 5))))
  (.and (.not (.eq (walkT H (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) C0))
    (.le (lenT (walkT H (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) (addT (lenT (.var 4)) (lenT (.var 0)))))
theorem fit_sub (H:Code 7) {n m:Nat}(s:Sub n m)(y p b T a C:Term n):
 subst s (fitFormula H y p b T a C)=fitFormula H (substTerm s y) (substTerm s p) (substTerm s b) (substTerm s T) (substTerm s a) (substTerm s C) := by
 unfold fitFormula fitGoal rowFit
 simp only[subst,subst_const_zero,subst_succT,subst_lenT,addT,subst_binary,walkT,substTerm,subst_args6]
theorem fit_paid (H:Code 7) (good:StepGood H):Derives [] (.all (embedOpen (fitOpen H))) := by
 have hE:embedOpen (fitOpen H)=fitFormula H (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction (fitOpen H))) ?_) ?_
 · unfold pindBase instanceOf;rw[hE,fit_sub]
   exact fit_base H _ _ _ _ _
 · apply Derives.allI
   unfold pindParent;rw[hE,fit_sub]
   simpa only[substTerm,msT_eq] using fit_half H good (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem fit_at (H:Code 7) (good:StepGood H) {n:Nat}(y p b T a C:Term n):
 Derives [] (fitFormula H y p b T a C) := by
 have h:=reopen_first _ (fit_paid H good)
 change Derives [] (fitFormula H (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) at h
 have hs:=Derives.sub (args6 y p b T a C) h
 rw[fit_sub] at hs;exact hs

-- Uniform actual recurrence for any represented width with explicit
-- physical fit; not a numeric loop on a possibly huge count.
theorem walk_paid_half (H:Code 7) (good:StepGood H) {n:Nat}(y p b T a C:Term n):
 Derives [] (.imp (.and (rowFit y a C) (.not (.eq y C0)))
  (.eq (walkT H y p b T a C) (stepT H (walkT H (mspT y C1) p b T a C) (mspT y C1) p b T a C))) := by
 apply Derives.impI
 let X:Form n:=.and (rowFit y a C) (.not (.eq y C0))
 have h:Derives [X] X:=Derives.hyp (by simp)
 let v:=mspT y C1
 have hn:=Derives.andR h
 have hf:=Derives.andL h
 have hl:=Derives.impE (weak0 (len_half_obj y)) hn
 have hlen:=eq_trans_obj (binary_congr_right .add (lenT a) _ _ hl) (weak0 (add_succ_obj _ _))
 have hp:=replace_le_left (unary_congr_obj .succ _ _ hlen) (Derives.andR hf)
 have hp0:=le_trans _ _ _ (mono_apply _ _ (weak0 (refl_source (succT (addT (lenT a) (lenT v)))))) hp
 have hv:=Derives.andI (Derives.andL hf) hp0
 have hh:=Derives.impE (weak0 (fit_at H good v p b T a C)) hv
 let z:=walkT H v p b T a C
 let next:=stepT H z v p b T a C
 have gs:=Derives.impE (weak0 (good n z v p b T a C)) (Derives.andL hh)
 have hn0:=le_trans _ _ _ (Derives.andR gs)
    (Derives.impE (Derives.andR (weak0 (shift_source (lenT z) (addT (lenT a) (lenT v))))) (Derives.andR hh))
 have hn1:=replace_le_right (eq_symm_object hlen) hn0
 have hs:=Derives.impE (Derives.andR (weak0 (shift_source (lenT next) (addT (lenT a) (lenT y))))) hn1
 have hc:=length_strict_numeric next C (le_trans _ _ _ hs (Derives.andR hf))
 exact walk_half (H:=H) y p b T a C hn hc

-- Actual fixed paid cap: smash(smash(y,1),1), no numerical iteration.
def paidCap {n:Nat}(y:Term n):Term n:=smashT (smashT y C1) C1
theorem onePowerLen {n:Nat}(y:Term n):Derives [] (.eq (lenT (smashT y C1)) (succT (lenT y))) := by
 have h:=Derives.impE (Z2163.shiftLen y C1) (succ_ne_zero_obj C0)
 have h0:=eq_trans_obj (unary_congr_obj .len _ _ (eq_symm_object (Z2163.mulOneRight (smashT y C1)))) h
 exact eq_trans_obj h0 (eq_trans_obj (binary_congr_right .add (lenT y) _ _ lenOne)
  (eq_trans_obj (add_succ_obj (lenT y) C0) (unary_congr_obj .succ _ _ (add_zero_obj _))))
theorem paidCapLen {n:Nat}(y:Term n):Derives [] (.eq (lenT (paidCap y)) (succT (succT (lenT y)))) :=
 eq_trans_obj (onePowerLen (smashT y C1)) (unary_congr_obj .succ _ _ (onePowerLen y))
theorem capFit {n:Nat}(y:Term n):Derives [] (rowFit y C1 (paidCap y)) := by
 have hn:Derives [] (.not (.eq (C1:Term n) C0)):=succ_ne_zero_obj C0
 have hl:=eq_trans_obj (binary_congr_left .add _ _ (lenT y) lenOne) (eq_trans_obj (Z2163.addSuccLeft C0 (lenT y)) (unary_congr_obj .succ _ _ (Derives.andL (numArith_at (lenT y)))))
 exact Derives.andI hn (replace_le_right (eq_symm_object (paidCapLen y))
  (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hl)) (refl_source _)))
-- Concrete full paid-width Code3 maps.
def projectCode : Code 3 := .compose (projectT (.var 0) (.var 1) (.var 2) (paidCap (.var 0)))
def liftCode : Code 3 := .compose (liftT (.var 0) (.var 1) (.var 2) (paidCap (.var 0)))
def projectActual {n:Nat}(y m w:Term n):Term n:=ternary projectCode y m w
def liftActual {n:Nat}(y m w:Term n):Term n:=ternary liftCode y m w

theorem projectActual_expand {n:Nat}(y m w:Term n):Derives [] (.eq (projectActual y m w) (projectT y m w (paidCap y))) := by
 let s:Sub 3 n:=Fin.cases y (Fin.cases m (fun _=>w))
 let body:Term 3:=projectT (.var 0) (.var 1) (.var 2) (paidCap (.var 0))
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=projectT y m w (paidCap y):=by
   unfold body paidCap
   rw[subst_projectT]
   simp only[smashT,subst_binary,subst_const_one,substTerm,s]
   rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,projectActual,projectCode,ternary,body,s] using ht
theorem subst_liftT {n m:Nat}(s:Sub n m)(y p b C:Term n):
 substTerm s (liftT y p b C)=liftT (substTerm s y) (substTerm s p) (substTerm s b) (substTerm s C) := by
 unfold liftT walkT
 rw[substTerm,subst_args6]
 simp only[subst_const_zero,subst_const_one]
theorem liftActual_expand {n:Nat}(y m w:Term n):Derives [] (.eq (liftActual y m w) (liftT y m w (paidCap y))) := by
 let s:Sub 3 n:=Fin.cases y (Fin.cases m (fun _=>w))
 let body:Term 3:=liftT (.var 0) (.var 1) (.var 2) (paidCap (.var 0))
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=liftT y m w (paidCap y):=by
   unfold body paidCap
   rw[subst_liftT]
   simp only[smashT,subst_binary,subst_const_one,substTerm,s]
   rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,liftActual,liftCode,ternary,body,s] using ht
theorem projectActual_fit {n:Nat}(y m w:Term n):
 Derives [] (.and (.not (.eq (projectActual y m w) C0))
    (.le (lenT (projectActual y m w)) (addT (lenT C1) (lenT y)))) := by
 have hf:=Derives.impE (fit_at projectStep project_stepGood y m w C0 C1 (paidCap y)) (capFit y)
 have he:=projectActual_expand y m w
 exact Derives.andI (nonzero_transport _ _ he (Derives.andL hf))
  (replace_le_left (eq_symm_object (unary_congr_obj .len _ _ he)) (Derives.andR hf))
theorem liftActual_fit {n:Nat}(y m w:Term n):
 Derives [] (.and (.not (.eq (liftActual y m w) C0))
    (.le (lenT (liftActual y m w)) (addT (lenT C1) (lenT y)))) := by
 have hf:=Derives.impE (fit_at liftStep lift_stepGood y m w C0 C1 (paidCap y)) (capFit y)
 have he:=liftActual_expand y m w
 exact Derives.andI (nonzero_transport _ _ he (Derives.andL hf))
  (replace_le_left (eq_symm_object (unary_congr_obj .len _ _ he)) (Derives.andR hf))

theorem project_half_keep {n:Nat}{Γ:List (Form n)}(y m w C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0)))
 (hm:Derives Γ (.eq (bitT m (lenT (mspT y C1))) C0)):
 Derives Γ (.eq (projectT y m w C) (projectT (mspT y C1) m w C)) :=
 eq_trans_obj (Derives.impE (weak0 (walk_paid_half projectStep project_stepGood y m w C0 C1 C))
  (Derives.andI hf hn)) (project_keep _ _ _ _ _ _ _ hm)
theorem project_half_take {n:Nat}{Γ:List (Form n)}(y m w C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0)))
 (hm:Derives Γ (.eq (bitT m (lenT (mspT y C1))) C1)):
 Derives Γ (.eq (projectT y m w C)
   (appendT (projectT (mspT y C1) m w C) (bitT w (lenT (mspT y C1))))) :=
 eq_trans_obj (Derives.impE (weak0 (walk_paid_half projectStep project_stepGood y m w C0 C1 C))
  (Derives.andI hf hn)) (project_take _ _ _ _ _ _ _ hm)
theorem lift_half {n:Nat}{Γ:List (Form n)}(y m w C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0))):
 Derives Γ (.eq (liftT y m w C)
   (appendT (liftT (mspT y C1) m w C) (liftBit (mspT y C1) m w C))) :=
 eq_trans_obj (Derives.impE (weak0 (walk_paid_half liftStep lift_stepGood y m w C0 C1 C))
  (Derives.andI hf hn)) (weak0 (lift_expand _ _ _ _ _ _ _))

-- One level of the actual parent fit and marker; no separate premise
-- that a smaller width fits the same cap.
theorem parent_fit {n:Nat}{Γ:List (Form n)}(y C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0))):
 Derives Γ (rowFit (mspT y C1) C1 C) := by
 let v:=mspT y C1
 have hl:=Derives.impE (weak0 (len_half_obj y)) hn
 have he:=eq_trans_obj (binary_congr_right .add (lenT C1) _ _ hl) (weak0 (add_succ_obj _ _))
 have hs:=replace_le_left (unary_congr_obj .succ _ _ he) (Derives.andR hf)
 exact Derives.andI (Derives.andL hf)
   (le_trans _ _ _ (mono_apply _ _ (weak0 (refl_source (succT (addT (lenT C1) (lenT v)))))) hs)
theorem lift_half_bits {n:Nat}{Γ:List (Form n)}(y m w C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0))):
 Derives Γ (.and
  (.eq (lenT (liftT y m w C)) (succT (lenT (liftT (mspT y C1) m w C))))
  (.eq (bitT (liftT y m w C) (indexZ (liftT (mspT y C1) m w C))) (liftBit (mspT y C1) m w C))) := by
 let v:=mspT y C1
 have hp:=parent_fit y C hf hn
 have h0:=Derives.impE (weak0 (fit_at liftStep lift_stepGood v m w C0 C1 C)) hp
 have he:=lift_half y m w C hf hn
 have hb:=Derives.impE (weak0 (append_marked_facts (liftT v m w C) (liftBit v m w C) (liftBit_boolean v m w C))) (Derives.andL h0)
 exact Derives.andI (eq_trans_obj (unary_congr_obj .len _ _ he) (Derives.andL (Derives.andR hb)))
  (eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (indexZ (liftT v m w C)) he))
   (Derives.andR (Derives.andR hb)))

#print axioms project_expand
#print axioms lift_expand
#print axioms append_marked_facts
#print axioms project_stepGood
#print axioms lift_stepGood
#print axioms fit_paid
#print axioms fit_at
#print axioms walk_paid_half
#print axioms capFit
#print axioms projectActual_expand
#print axioms liftActual_expand
#print axioms projectActual_fit
#print axioms liftActual_fit
#print axioms project_half_keep
#print axioms project_half_take
#print axioms lift_half
#print axioms parent_fit
#print axioms lift_half_bits

-- The count of selected coordinates does not depend on witness values:
-- actual marked output lengths agree with the same walk on all zero.
def rankLenF {n:Nat}(y m w C:Term n):Form n :=
 .imp (rowFit y C1 C) (.eq (lenT (projectT y m w C)) (lenT (projectT y m C0 C)))
theorem project_zero {n:Nat}{Γ:List (Form n)}(m w C:Term n)(hf:Derives Γ (rowFit C0 C1 C)):
 Derives Γ (.eq (projectT C0 m w C) C1) := by
 have hlen:Derives [] (.eq (addT (lenT (C1:Term n)) (lenT C0)) (lenT C1)):=eq_trans_obj (binary_congr_right .add (lenT C1) _ _ len_zero_obj) (add_zero_obj _)
 have hc:=length_strict_numeric C1 C (replace_le_left (unary_congr_obj .succ _ _ (weak0 hlen)) (Derives.andR hf))
 exact walk_zero (H:=projectStep) m w C0 C1 C hc
theorem rankLen_base {n:Nat}(m w C:Term n):Derives [] (rankLenF C0 m w C) := by
 apply Derives.impI
 have hf:Derives [rowFit C0 C1 C] (rowFit C0 C1 C):=Derives.hyp (by simp)
 exact unary_congr_obj .len _ _ (eq_trans_obj (project_zero m w C hf) (eq_symm_object (project_zero m C0 C hf)))
theorem rankLen_half {n:Nat}(y m w C:Term n):
 Derives [] (.imp (rankLenF (mspT y C1) m w C) (rankLenF y m w C)) := by
 apply Derives.impI;apply Derives.impI
 let v:=mspT y C1
 let Γ:List (Form n):=[rowFit y C1 C,rankLenF v m w C]
 have hf:Derives Γ (rowFit y C1 C):=Derives.hyp (by simp[Γ])
 have hi:Derives Γ (rankLenF v m w C):=Derives.hyp (by simp[Γ])
 apply Derives.orE (weak0 (em_obj (.eq y C0)))
 · have he:Derives (.eq y C0::Γ) (.eq y C0):=Derives.hyp (by simp)
   have h0:=rowFit_transport y C0 C1 C he (wcons _ hf)
   have hp:=project_zero m w C h0
   have hz:=project_zero m C0 C h0
   have h1:=walk_congr (H:=projectStep) y C0 m w C0 C1 C he
   have h2:=walk_congr (H:=projectStep) y C0 m C0 C0 C1 C he
   exact unary_congr_obj .len _ _ (eq_trans_obj h1 (eq_trans_obj hp (eq_symm_object (eq_trans_obj h2 hz))))
 · let Δ:List (Form n):=.not (.eq y C0)::Γ
   have hn:Derives Δ (.not (.eq y C0)):=Derives.hyp (by simp[Δ])
   have hff:Derives Δ (rowFit y C1 C):=wcons _ hf
   have hv:=parent_fit y C hff hn
   have hr:=Derives.impE (wcons _ hi) hv
   apply Derives.orE (weak0 (bit_boolean (mspT m (lenT v))))
   · have hm:Derives (.eq (bitT m (lenT v)) C0::Δ) (.eq (bitT m (lenT v)) C0):=Derives.hyp (by simp[bitT])
     have h1:=project_half_keep y m w C (wcons _ hff) (wcons _ hn) hm
     have h2:=project_half_keep y m C0 C (wcons _ hff) (wcons _ hn) hm
     exact eq_trans_obj (unary_congr_obj .len _ _ h1) (eq_trans_obj (wcons _ hr) (eq_symm_object (unary_congr_obj .len _ _ h2)))
   · have hm:Derives (.eq (bitT m (lenT v)) C1::Δ) (.eq (bitT m (lenT v)) C1):=Derives.hyp (by simp[bitT])
     have h1:=project_half_take y m w C (wcons _ hff) (wcons _ hn) hm
     have h2:=project_half_take y m C0 C (wcons _ hff) (wcons _ hn) hm
     let Δ1:=.eq (bitT m (lenT v)) C1::Δ
     have hv1:Derives Δ1 (rowFit v C1 C):=wcons _ hv
     have hNZ1:=Derives.andL (Derives.impE (weak0 (fit_at projectStep project_stepGood v m w C0 C1 C)) hv1)
     have hNZ2:=Derives.andL (Derives.impE (weak0 (fit_at projectStep project_stepGood v m C0 C0 C1 C)) hv1)
     have ha1:=Derives.andL (Derives.andR (Derives.impE (weak0 (append_marked_facts (projectT v m w C) (bitT w (lenT v)) (bit_boolean _))) hNZ1))
     have ha2:=Derives.andL (Derives.andR (Derives.impE (weak0 (append_marked_facts (projectT v m C0 C) (bitT C0 (lenT v)) (bit_boolean _))) hNZ2))
     exact eq_trans_obj (unary_congr_obj .len _ _ h1) (eq_trans_obj ha1
       (eq_trans_obj (unary_congr_obj .succ _ _ (wcons _ hr)) (eq_symm_object (eq_trans_obj (unary_congr_obj .len _ _ h2) ha2))))
def rankLenO : OpenFormula 4 :=
 .imp (.and (.not (.eq C1 C0)) (.le (succT (addT (lenT C1) (lenT (.var 0)))) (lenT (.var 3))))
  (.eq (lenT (projectT (.var 0) (.var 1) (.var 2) (.var 3))) (lenT (projectT (.var 0) (.var 1) C0 (.var 3))))
theorem rankLen_sub {n m:Nat}(s:Sub n m)(y p w C:Term n):
 subst s (rankLenF y p w C)=rankLenF (substTerm s y) (substTerm s p) (substTerm s w) (substTerm s C) := by
 unfold rankLenF rowFit
 simp only[subst,subst_const_one,subst_const_zero,subst_succT,subst_lenT,addT,subst_binary,subst_projectT]
theorem rankLen_paid:Derives [] (.all (embedOpen rankLenO)) := by
 have he:embedOpen rankLenO=rankLenF (.var 0:Term 4) (.var 1) (.var 2) (.var 3):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction rankLenO)) ?_) ?_
 · unfold pindBase instanceOf;rw[he,rankLen_sub]
   exact rankLen_base _ _ _
 · apply Derives.allI
   unfold pindParent;rw[he,rankLen_sub]
   simpa only[substTerm,msT_eq] using rankLen_half (.var 0:Term 4) (.var 1) (.var 2) (.var 3)
theorem rankLen_at {n:Nat}(y p w C:Term n):Derives [] (rankLenF y p w C) := by
 have h:=reopen_first _ rankLen_paid
 change Derives [] (rankLenF (.var 0:Term 4) (.var 1) (.var 2) (.var 3)) at h
 let s:Sub 4 n:=Fin.cases y (Fin.cases p (Fin.cases w (fun _=>C)))
 have hs:=Derives.sub s h
 rw[rankLen_sub] at hs;simpa only[List.map_nil,substTerm,s] using hs
theorem rank_independent {n:Nat}{Γ:List (Form n)}(y p w C:Term n)
 (hf:Derives Γ (rowFit y C1 C)):
 Derives Γ (.eq (indexZ (projectT y p w C)) (rankT y p C)) := by
 have hl:=Derives.impE (weak0 (rankLen_at y p w C)) hf
 have hn1:=Derives.andL (Derives.impE (weak0 (fit_at projectStep project_stepGood y p w C0 C1 C)) hf)
 have hn2:=Derives.andL (Derives.impE (weak0 (fit_at projectStep project_stepGood y p C0 C0 C1 C)) hf)
 exact succ_inj_source _ _ (eq_trans_obj (eq_symm_object (marker_index _ hn1)) (eq_trans_obj hl (marker_index _ hn2)))

-- Lift appends *every* source coordinate and therefore exact width.
def liftLenF {n:Nat}(y p w C:Term n):Form n:=
 .imp (rowFit y C1 C) (.eq (lenT (liftT y p w C)) (addT (lenT C1) (lenT y)))
theorem liftLen_base {n:Nat}(p w C:Term n):Derives [] (liftLenF C0 p w C) := by
 apply Derives.impI
 have h:Derives [rowFit C0 C1 C] (rowFit C0 C1 C):=Derives.hyp (by simp)
 have he:Derives [] (.eq (addT (lenT (C1:Term n)) (lenT C0)) (lenT C1)):=eq_trans_obj (binary_congr_right .add (lenT C1) _ _ len_zero_obj) (add_zero_obj _)
 have hc:=length_strict_numeric C1 C (replace_le_left (unary_congr_obj .succ _ _ (weak0 he)) (Derives.andR h))
 exact eq_trans_obj (unary_congr_obj .len _ _ (walk_zero (H:=liftStep) p w C0 C1 C hc)) (eq_symm_object (weak0 he))
theorem liftLen_half {n:Nat}(y p w C:Term n):
 Derives [] (.imp (liftLenF (mspT y C1) p w C) (liftLenF y p w C)) := by
 apply Derives.impI;apply Derives.impI
 let v:=mspT y C1
 let Γ:List (Form n):=[rowFit y C1 C,liftLenF v p w C]
 have hf:Derives Γ (rowFit y C1 C):=Derives.hyp (by simp[Γ])
 have hi:Derives Γ (liftLenF v p w C):=Derives.hyp (by simp[Γ])
 apply Derives.orE (weak0 (em_obj (.eq y C0)))
 · have he:Derives (.eq y C0::Γ) (.eq y C0):=Derives.hyp (by simp)
   have hf0:=rowFit_transport y C0 C1 C he (wcons _ hf)
   have h0:=Derives.impE (weak0 (liftLen_base p w C)) hf0
   have he0:=walk_congr (H:=liftStep) y C0 p w C0 C1 C he
   exact eq_trans_obj (unary_congr_obj .len _ _ he0)
    (eq_trans_obj h0 (binary_congr_right .add (lenT C1) _ _ (unary_congr_obj .len _ _ (eq_symm_object he))))
 · let Δ:List (Form n):=.not (.eq y C0)::Γ
   have hn:Derives Δ (.not (.eq y C0)):=Derives.hyp (by simp[Δ])
   have hff:Derives Δ (rowFit y C1 C):=wcons _ hf
   have hp:=parent_fit y C hff hn
   have h0:=Derives.impE (wcons _ hi) hp
   have hb:=lift_half_bits y p w C hff hn
   have hl:=Derives.impE (weak0 (len_half_obj y)) hn
   have hlen:=eq_trans_obj (binary_congr_right .add (lenT C1) _ _ hl) (weak0 (add_succ_obj _ _))
   exact eq_trans_obj (Derives.andL hb) (eq_trans_obj (unary_congr_obj .succ _ _ h0) (eq_symm_object hlen))
def liftLenO : OpenFormula 4 :=
 .imp (.and (.not (.eq C1 C0)) (.le (succT (addT (lenT C1) (lenT (.var 0)))) (lenT (.var 3))))
  (.eq (lenT (liftT (.var 0) (.var 1) (.var 2) (.var 3))) (addT (lenT C1) (lenT (.var 0))))
theorem liftLen_sub {n m:Nat}(s:Sub n m)(y p w C:Term n):
 subst s (liftLenF y p w C)=liftLenF (substTerm s y) (substTerm s p) (substTerm s w) (substTerm s C) := by
 unfold liftLenF rowFit
 simp only[subst,subst_const_one,subst_const_zero,subst_succT,subst_lenT,addT,subst_binary,subst_liftT]
theorem liftLen_paid:Derives [] (.all (embedOpen liftLenO)) := by
 have he:embedOpen liftLenO=liftLenF (.var 0:Term 4) (.var 1) (.var 2) (.var 3):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction liftLenO)) ?_) ?_
 · unfold pindBase instanceOf;rw[he,liftLen_sub]
   exact liftLen_base _ _ _
 · apply Derives.allI
   unfold pindParent;rw[he,liftLen_sub]
   simpa only[substTerm,msT_eq] using liftLen_half (.var 0:Term 4) (.var 1) (.var 2) (.var 3)
theorem liftLen_at {n:Nat}(y p w C:Term n):Derives [] (liftLenF y p w C) := by
 have h:=reopen_first _ liftLen_paid
 change Derives [] (liftLenF (.var 0:Term 4) (.var 1) (.var 2) (.var 3)) at h
 let s:Sub 4 n:=Fin.cases y (Fin.cases p (Fin.cases w (fun _=>C)))
 have hs:=Derives.sub s h
 rw[liftLen_sub] at hs;simpa only[List.map_nil,substTerm,s] using hs
theorem liftActual_len {n:Nat}(y p w:Term n):
 Derives [] (.eq (lenT (liftActual y p w)) (succT (lenT y))) := by
 have h:=Derives.impE (liftLen_at y p w (paidCap y)) (capFit y)
 have hl:=eq_trans_obj (binary_congr_left .add _ _ (lenT y) lenOne)
  (eq_trans_obj (Z2163.addSuccLeft C0 (lenT y)) (unary_congr_obj .succ _ _ (Derives.andL (numArith_at (lenT y)))))
 exact eq_trans_obj (unary_congr_obj .len _ _ (liftActual_expand y p w)) (eq_trans_obj h hl)

#print axioms rankLen_half
#print axioms rankLen_at
#print axioms rank_independent
#print axioms liftLen_half
#print axioms liftLen_at
#print axioms liftActual_len
-- Actual earlier-bit preservation in the selected append branch.
theorem append_earlier_general {n:Nat}{Γ:List (Form n)}(z e i:Term n)
 (hb:Derives [] (boolForm e))(hn:Derives Γ (.not (.eq z C0)))
 (hi:Derives Γ (strictF i (indexZ z))):
 Derives Γ (.eq (bitT (appendT z e) i) (bitT z i)) := by
 have one(v:Bool)(he:Derives (.eq e (cv v)::Γ) (.eq e (cv v))):
  Derives (.eq e (cv v)::Γ) (.eq (bitT (appendT z e) i) (bitT z i)) := by
   have hx:=append_bit_congr z e _ he
   exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i hx))
    (append_earlier_bit z i v (wcons _ hn) (wcons _ hi))
 apply Derives.orE (weak0 hb)
 · exact one false (Derives.hyp (by simp[cv]))
 · exact one true (Derives.hyp (by simp[cv]))

theorem project_half_new_bit {n:Nat}{Γ:List (Form n)}(y m w C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0)))
 (hm:Derives Γ (.eq (bitT m (lenT (mspT y C1))) C1)):
 Derives Γ (.eq (bitT (projectT y m w C) (rankT (mspT y C1) m C)) (bitT w (lenT (mspT y C1)))) := by
 let v:=mspT y C1
 let old:=projectT v m w C
 have hp:=parent_fit y C hf hn
 have h0:=Derives.andL (Derives.impE (weak0 (fit_at projectStep project_stepGood v m w C0 C1 C)) hp)
 have he:=project_half_take y m w C hf hn hm
 have hb:=Derives.impE (weak0 (append_marked_facts old (bitT w (lenT v)) (bit_boolean _))) h0
 have hr:=eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (indexZ old) he))
  (Derives.andR (Derives.andR hb))
 exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_right .msp _ _ _ (eq_symm_object (rank_independent v m w C hp)))) hr
theorem lift_half_source_bit {n:Nat}{Γ:List (Form n)}(y m w C:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0))):
 Derives Γ (.eq (bitT (liftT y m w C) (lenT (mspT y C1))) (liftBit (mspT y C1) m w C)) := by
 let v:=mspT y C1
 have hp:=parent_fit y C hf hn
 have hNZ:=Derives.andL (Derives.impE (weak0 (fit_at liftStep lift_stepGood v m w C0 C1 C)) hp)
 have hl:=Derives.impE (weak0 (liftLen_at v m w C)) hp
 have hs:Derives Γ (.eq (addT (lenT C1) (lenT v)) (succT (lenT v))):=eq_trans_obj (binary_congr_left .add _ _ (lenT v) (weak0 lenOne))
  (eq_trans_obj (weak0 (Z2163.addSuccLeft C0 (lenT v))) (unary_congr_obj .succ _ _ (weak0 (Derives.andL (numArith_at (lenT v))))))
 have hi:=succ_inj_source _ _ (eq_trans_obj (eq_symm_object (marker_index _ hNZ)) (eq_trans_obj hl hs))
 have hb:=Derives.andR (lift_half_bits y m w C hf hn)
 exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_right .msp _ _ _ (eq_symm_object hi))) hb
theorem project_half_old {n:Nat}{Γ:List (Form n)}(y m w C i:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0)))
 (hi:Derives Γ (strictF i (indexZ (projectT (mspT y C1) m w C)))):
 Derives Γ (.eq (bitT (projectT y m w C) i) (bitT (projectT (mspT y C1) m w C) i)) := by
 let v:=mspT y C1
 let old:=projectT v m w C
 have hp:=parent_fit y C hf hn
 have h0:=Derives.andL (Derives.impE (weak0 (fit_at projectStep project_stepGood v m w C0 C1 C)) hp)
 apply Derives.orE (weak0 (bit_boolean (mspT m (lenT v))))
 · have hm:Derives (.eq (bitT m (lenT v)) C0::Γ) (.eq (bitT m (lenT v)) C0):=Derives.hyp (by simp[bitT])
   have he:=project_half_keep y m w C (wcons _ hf) (wcons _ hn) hm
   exact unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i he)
 · have hm:Derives (.eq (bitT m (lenT v)) C1::Γ) (.eq (bitT m (lenT v)) C1):=Derives.hyp (by simp[bitT])
   have he:=project_half_take y m w C (wcons _ hf) (wcons _ hn) hm
   exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i he))
    (append_earlier_general old (bitT w (lenT v)) i (bit_boolean _) (wcons _ h0) (wcons _ hi))
theorem lift_half_old {n:Nat}{Γ:List (Form n)}(y m w C i:Term n)
 (hf:Derives Γ (rowFit y C1 C))(hn:Derives Γ (.not (.eq y C0)))
 (hi:Derives Γ (strictF i (indexZ (liftT (mspT y C1) m w C)))):
 Derives Γ (.eq (bitT (liftT y m w C) i) (bitT (liftT (mspT y C1) m w C) i)) := by
 let v:=mspT y C1
 let old:=liftT v m w C
 have hp:=parent_fit y C hf hn
 have h0:=Derives.andL (Derives.impE (weak0 (fit_at liftStep lift_stepGood v m w C0 C1 C)) hp)
 have he:=lift_half y m w C hf hn
 exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i he))
  (append_earlier_general old (liftBit v m w C) i (liftBit_boolean v m w C) h0 hi)

theorem archived_project_fit : Archived.PrintedProvable (Archived.closeAll
 (.and (.not (.eq (projectActual (.var 0:Term 3) (.var 1) (.var 2)) C0))
  (.le (lenT (projectActual (.var 0:Term 3) (.var 1) (.var 2))) (addT (lenT C1) (lenT (.var 0)))))) :=
 exact_archived_transfer _ (projectActual_fit _ _ _)
theorem archived_lift_width : Archived.PrintedProvable (Archived.closeAll
 (.eq (lenT (liftActual (.var 0:Term 3) (.var 1) (.var 2))) (succT (lenT (.var 0))))) :=
 exact_archived_transfer _ (liftActual_len _ _ _)
theorem archived_rank : Archived.PrintedProvable (Archived.closeAll
 (.imp (rowFit (.var 0:Term 4) C1 (.var 3)) (.eq
  (indexZ (projectT (.var 0:Term 4) (.var 1) (.var 2) (.var 3)))
  (rankT (.var 0) (.var 1) (.var 3))))) := by
 apply exact_archived_transfer
 apply Derives.impI
 exact rank_independent _ _ _ _ (Derives.hyp (by simp))

#print axioms append_earlier_general
#print axioms project_half_new_bit
#print axioms lift_half_source_bit
#print axioms project_half_old
#print axioms lift_half_old
#print axioms archived_project_fit
#print axioms archived_lift_width
#print axioms archived_rank
end
end G2188Maps
