namespace R2185
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154
open R2169 R2177 R2177Bits D2162 D2170 D2178
noncomputable section
set_option maxHeartbeats 8000000
-- Arbitrary equal-length carriers have equal unary smash, established by
-- the actual all-ones predecessor and primitive least-power length theorem.
theorem smash_equal_length {n:Nat}{Γ:List (Form n)}(p q:Term n)
    (h:Derives Γ (.eq (lenT p) (lenT q))):
    Derives Γ (.eq (smashT p C1) (smashT q C1)):=by
  let P:=smashT p C1
  let Q:=smashT q C1
  apply Derives.orE (weak0 (total_source P Q))
  · apply Derives.dne;apply Derives.notI
    let Δ:List (Form n):=[.not (.eq P Q),.le P Q]++Γ
    have hn:Derives Δ (.not (.eq P Q)):=Derives.hyp (by simp [Δ])
    have hl:Derives Δ (.le P Q):=Derives.hyp (by simp [Δ])
    have he:=succ_le_intro P Q hl hn
    have hs:=replace_le_right (eq_symm_object (weak0 (ones_succ q))) he
    have hp:=Derives.impE (Derives.andL (weak0 (shift_source P (onesOf q)))) hs
    have hlen:Derives Δ (.eq (lenT (onesOf q)) (lenT p)):=eq_trans_obj (weak0 (Derives.andL (onesShape_at q))) (eq_symm_object (wcons (.not (.eq P Q)) (wcons (.le P Q) h)))
    have hsmall:=Derives.impE (weak0 (Z2163.length_fit_smash p (onesOf q)))
      (replace_le_left (eq_symm_object hlen) (weak0 (refl_source (lenT p))))
    exact Derives.notE (Derives.andR hsmall)
      (Derives.impE (weak0 (anti_source (onesOf q) P)) (Derives.andI (Derives.andL hsmall) hp))
  · apply Derives.dne;apply Derives.notI
    let Δ:List (Form n):=[.not (.eq P Q),.le Q P]++Γ
    have hn:Derives Δ (.not (.eq P Q)):=Derives.hyp (by simp [Δ])
    have hl:Derives Δ (.le Q P):=Derives.hyp (by simp [Δ])
    have hn':Derives Δ (.not (.eq Q P)):=by
      apply Derives.notI
      exact Derives.notE (wcons _ hn) (eq_symm_object (Derives.hyp (by simp)))
    have he:=succ_le_intro Q P hl hn'
    have hs:=replace_le_right (eq_symm_object (weak0 (ones_succ p))) he
    have hp:=Derives.impE (Derives.andL (weak0 (shift_source Q (onesOf p)))) hs
    have hlen:Derives Δ (.eq (lenT (onesOf p)) (lenT q)):=eq_trans_obj (weak0 (Derives.andL (onesShape_at p))) (wcons (.not (.eq P Q)) (wcons (.le Q P) h))
    have hsmall:=Derives.impE (weak0 (Z2163.length_fit_smash q (onesOf p)))
      (replace_le_left (eq_symm_object hlen) (weak0 (refl_source (lenT q))))
    exact Derives.notE (Derives.andR hsmall)
      (Derives.impE (weak0 (anti_source (onesOf p) Q)) (Derives.andI (Derives.andL hsmall) hp))

theorem ones_equal_length {n:Nat}{Γ:List (Form n)}(p q:Term n)(h:Derives Γ (.eq (lenT p) (lenT q))):
    Derives Γ (.eq (onesOf p) (onesOf q)):=by
  have hs:=smash_equal_length p q h
  exact succ_inj_source _ _ (eq_trans_obj (weak0 (ones_succ p)) (eq_trans_obj hs (eq_symm_object (weak0 (ones_succ q)))))
theorem capped_equal_length {n:Nat}{Γ:List (Form n)}(p q b T:Term n)(h:Derives Γ (.eq (lenT p) (lenT q))):
    Derives Γ (.eq (D2154.cappedT p b T) (D2154.cappedT q b T)):=by
  exact eq_trans_obj (eq_symm_object (weak0 (onesCap_at p b T)))
    (eq_trans_obj (D2154.capped_congr _ _ b T (ones_equal_length p q h)) (weak0 (onesCap_at q b T)))
theorem paid_equal_length {n:Nat}{Γ:List (Form n)}(p q b T:Term n)(h:Derives Γ (.eq (lenT p) (lenT q)))
    (hT:Derives Γ (.le C1 T)):
    Derives Γ (.eq (R2169.paidT p b T) (R2169.paidT q b T)):=by
  exact eq_trans_obj (Derives.impE (weak0 (recurrence_at p b T)) hT)
    (eq_trans_obj (capped_equal_length p q b T h) (eq_symm_object (Derives.impE (weak0 (recurrence_at q b T)) hT)))
theorem rowBit_equal_length {n:Nat}{Γ:List (Form n)}(p q b T j:Term n)(h:Derives Γ (.eq (lenT p) (lenT q)))
    (hT:Derives Γ (.le C1 T)):
    Derives Γ (.eq (rowBitT p b T j) (rowBitT q b T j)):=by
  exact eq_trans_obj (weak0 (rowBit_expand p b T j))
    (eq_trans_obj (binary_congr_left oldEq _ _ j (paid_equal_length p q b T h hT))
      (eq_symm_object (weak0 (rowBit_expand q b T j))))

-- Original R2161 outer row packing (no alternative serializer).
def outerStep : Code 6 := .compose
  (.app rowLoop ![.var 3,.var 1,.var 2,.var 4,.var 0,.var 5])
def outerLoop : Code 5 := .notation (.compose C1) outerStep outerStep (.compose (.var 4))
def args5 {n:Nat}(q b y T C:Term n):Fin 5→Term n:=
  Fin.cases q (Fin.cases b (Fin.cases y (Fin.cases T (fun _=>C))))
def outerStepT {n:Nat}(a q b y T C:Term n):Term n:=.app outerStep (args6 a q b y T C)
def outerLoopT {n:Nat}(q b y T C:Term n):Term n:=.app outerLoop (args5 q b y T C)
theorem subst_args5 {n m:Nat}(s:Sub n m)(q b y T C:Term n):
    (fun j=>substTerm s (args5 q b y T C j))=args5 (substTerm s q) (substTerm s b)
      (substTerm s y) (substTerm s T) (substTerm s C):=by
  funext j
  have hj:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases hj with h|h|h|h|h <;>subst j <;>rfl
theorem outerStep_expand {n:Nat}(a q b y T C:Term n):Derives [] (.eq (outerStepT a q b y T C)
    (rowLoopT y q b T a C)):=by
  let t:Term 6:=.app rowLoop ![.var 3,.var 1,.var 2,.var 4,.var 0,.var 5]
  let s:Sub 6 n:=args6 a q b y T C
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=rowLoopT y q b T a C:=by
    unfold t rowLoopT
    change Term.app rowLoop _=Term.app rowLoop _
    congr; funext j
    have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
    rcases hj with h|h|h|h|h|h <;>subst j <;>rfl
  have hf:Derives [] (.eq (outerStepT a q b y T C) (substTerm s t)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,outerStepT,outerStep,t,s] using ht
  rw [he] at hf;exact hf
def outerBoundT {n:Nat}(q b y T C:Term n):Term n:=.app (.compose (.var 4:Term 5)) (args5 q b y T C)
theorem outerBound_eq {n:Nat}(q b y T C:Term n):Derives [] (.eq (outerBoundT q b y T C) C):=by
  let s:Sub 5 n:=args5 q b y T C
  have h:=Derives.sub s (Derives.ax (Ax.term (.var 4:Term 5)):Derives [] (embedOpen (termAxiom (.var 4:Term 5))))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,outerBoundT,s,args5] using h
theorem outerBase_eq {n:Nat}(b y T C:Term n):Derives [] (.eq (.app (.compose (C1:Term 4))
    (Fin.cases b (Fin.cases y (Fin.cases T (fun _=>C))))) C1):=by
  let s:Sub 4 n:=Fin.cases b (Fin.cases y (Fin.cases T (fun _=>C)))
  have h:=Derives.sub s (Derives.ax (Ax.term (C1:Term 4)):Derives [] (embedOpen (termAxiom (C1:Term 4))))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,subst_const_one,s] using h
theorem outerY {n:Nat}(s:Sub 5 n)(q b y T C:Term n)(h:s=args5 q b y T C)(f:Code 5)(t:Term 5):
    substTerm s (appY f t)=.app f (args5 (substTerm s t) b y T C):=by
  subst s
  unfold appY
  change Term.app f _=Term.app f _
  congr;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>exact Fin.elim0 j
theorem outerStepSub {n:Nat}(s:Sub 5 n)(q b y T C:Term n)(h:s=args5 q b y T C)(t u:Term 5):
    substTerm s (appStep outerStep t u)=outerStepT (substTerm s t) (substTerm s u) b y T C:=by
  subst s
  unfold appStep outerStepT
  change Term.app outerStep _=Term.app outerStep _
  congr;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>cases j using Fin.cases with
            | zero=>rfl
            | succ j=>exact Fin.elim0 j
theorem outerLoop_zero {n:Nat}{Γ:List (Form n)}(b y T C:Term n)(h:Derives Γ (.le C1 C)):
    Derives Γ (.eq (outerLoopT C0 b y T C) C1):=by
  let g:Code 4:=.compose C1
  let bd:Code 5:=.compose (.var 4)
  have h0:Derives [] (embedOpen (.imp (.le (appBase g) (appY bd z)) (.eq (appY outerLoop z) (appBase g)))):=by
    apply Derives.ax
    exact Ax.notation g outerStep outerStep bd _ (by simp [notationAxioms,outerLoop,g,bd,yVar])
  let s:Sub 5 n:=args5 C0 b y T C
  have hs:=Derives.sub s h0
  have hA:substTerm s (appBase g)=.app g (Fin.cases b (Fin.cases y (Fin.cases T (fun _=>C)))) :=rfl
  have hr:Derives [] (.imp (.le (.app g (Fin.cases b (Fin.cases y (Fin.cases T (fun _=>C))))) (outerBoundT C0 b y T C))
      (.eq (outerLoopT C0 b y T C) (.app g (Fin.cases b (Fin.cases y (Fin.cases T (fun _=>C))))))) :=by
    simpa only [List.map_nil,embedOpen,subst,hA,outerY s C0 b y T C rfl,subst_zero_hist,outerBoundT,outerLoopT,bd] using hs
  have hg:=outerBase_eq b y T C
  have hb:=outerBound_eq C0 b y T C
  exact eq_trans_obj (Derives.impE (weak0 hr) (replace_le_right (eq_symm_object (weak0 hb)) (replace_le_left (eq_symm_object (weak0 hg)) h))) (weak0 hg)
theorem outerLoop_digit {n:Nat}{Γ:List (Form n)}(q b y T C:Term n)(e:Bool)
    (hn:if e then True else Derives Γ (.not (.eq q C0)))
    (hcap:Derives Γ (.le (outerStepT (outerLoopT q b y T C) q b y T C) C)):
    Derives Γ (.eq (outerLoopT (digitT e q) b y T C) (outerStepT (outerLoopT q b y T C) q b y T C)):=by
  let g:Code 4:=.compose C1
  let bd:Code 5:=.compose (.var 4)
  let s:Sub 5 n:=args5 q b y T C
  have hq:s 0=q:=rfl
  have hsuc(t:Term 5):substTerm s (succ t)=succT (substTerm s t):=rfl
  have hb:=outerBound_eq (digitT e q) b y T C
  have hc:Derives Γ (.le (outerStepT (outerLoopT q b y T C) q b y T C) (outerBoundT (digitT e q) b y T C)):=
    replace_le_right (eq_symm_object (weak0 hb)) hcap
  cases e
  · have h0:Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z))
        (.le (appStep outerStep (appY outerLoop (.var 0)) (.var 0)) (appY bd (mul two (.var 0)))))
        (.eq (appY outerLoop (mul two (.var 0))) (appStep outerStep (appY outerLoop (.var 0)) (.var 0))))) :=by
      apply Derives.ax
      exact Ax.notation g outerStep outerStep bd _ (by simp [notationAxioms,outerLoop,g,bd,yVar])
    have hs:=Derives.sub s h0
    have ht:Derives [] (.imp (.and (.not (.eq q C0)) (.le (outerStepT (outerLoopT q b y T C) q b y T C) (outerBoundT (digitT false q) b y T C)))
        (.eq (outerLoopT (digitT false q) b y T C) (outerStepT (outerLoopT q b y T C) q b y T C))) :=by
      simpa only [List.map_nil,embedOpen,subst,outerY s q b y T C rfl,outerStepSub s q b y T C rfl,
        subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,hq,outerLoopT,outerBoundT,digitT,mulT_eq,bd] using hs
    exact Derives.impE (weak0 ht) (Derives.andI hn hc)
  · have h0:Derives [] (embedOpen (.imp
        (.le (appStep outerStep (appY outerLoop (.var 0)) (.var 0)) (appY bd (succ (mul two (.var 0)))))
        (.eq (appY outerLoop (succ (mul two (.var 0)))) (appStep outerStep (appY outerLoop (.var 0)) (.var 0))))) :=by
      apply Derives.ax
      exact Ax.notation g outerStep outerStep bd _ (by simp [notationAxioms,outerLoop,g,bd,yVar])
    have hs:=Derives.sub s h0
    have ht:Derives [] (.imp (.le (outerStepT (outerLoopT q b y T C) q b y T C) (outerBoundT (digitT true q) b y T C))
        (.eq (outerLoopT (digitT true q) b y T C) (outerStepT (outerLoopT q b y T C) q b y T C))) :=by
      simpa only [List.map_nil,embedOpen,subst,outerY s q b y T C rfl,outerStepSub s q b y T C rfl,
        subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,hq,outerLoopT,outerBoundT,digitT,mulT_eq,bd] using hs
    exact Derives.impE (weak0 ht) hc
theorem outerLoop_congr {n:Nat}{Γ:List (Form n)}(q q' b y T C:Term n)(h:Derives Γ (.eq q q')):
    Derives Γ (.eq (outerLoopT q b y T C) (outerLoopT q' b y T C)):=by
  let P:Form (n+1):=.eq (weaken (outerLoopT q b y T C)) (outerLoopT (.var 0) (weaken b) (weaken y) (weaken T) (weaken C))
  have hp(t:Term n):instanceOf P t=.eq (outerLoopT q b y T C) (outerLoopT t b y T C):=by
    unfold P instanceOf subst
    rw [subst_weaken_term]
    change Form.eq (outerLoopT q b y T C) (.app outerLoop (fun j=>substTerm (plug t)
      (args5 (.var 0) (weaken b) (weaken y) (weaken T) (weaken C) j)))=_
    rw [subst_args5]
    simp only [subst_weaken_term,substTerm,plug,outerLoopT];rfl
  rw [←hp q']
  apply Derives.eqReplace P q q' h
  rw [hp q];exact Derives.eqRefl _
theorem outerLoop_half {n:Nat}{Γ:List (Form n)}(q b y T C:Term n)(hn:Derives Γ (.not (.eq q C0)))
    (hc:Derives Γ (.le (outerStepT (outerLoopT (mspT q C1) b y T C) (mspT q C1) b y T C) C)):
    Derives Γ (.eq (outerLoopT q b y T C) (outerStepT (outerLoopT (mspT q C1) b y T C) (mspT q C1) b y T C)):=by
  let v:=mspT q C1
  have hp:Derives Γ (.or (.eq q (digitT false v)) (.eq q (digitT true v))) :=weak0 (parity_obj q)
  apply Derives.orE hp
  · have he:Derives (.eq q (digitT false v)::Γ) (.eq q (digitT false v)):=Derives.hyp (by simp)
    have hv:Derives (.eq q (digitT false v)::Γ) (.not (.eq v C0)):=by
      apply Derives.notI
      have hz:Derives (.eq v C0::.eq q (digitT false v)::Γ) (.eq v C0):=Derives.hyp (by simp)
      have ht:=eq_trans_obj (wcons _ he) (eq_trans_obj (binary_congr_right .mul C2 _ _ hz) (weak0 (mul_zero_obj C2)))
      exact Derives.notE (wcons _ (wcons _ hn)) ht
    exact eq_trans_obj (outerLoop_congr q _ b y T C he) (outerLoop_digit v b y T C false hv (wcons _ hc))
  · have he:Derives (.eq q (digitT true v)::Γ) (.eq q (digitT true v)):=Derives.hyp (by simp)
    exact eq_trans_obj (outerLoop_congr q _ b y T C he) (outerLoop_digit v b y T C true trivial (wcons _ hc))
-- Rectangular output size includes exactly one high marker.
def outerSize {n:Nat}(q y:Term n):Term n:=succT (mulT (lenT q) (lenT y))
def outerFit {n:Nat}(q y C:Term n):Form n:=.le (succT (outerSize q y)) (lenT C)
def outerGoal {n:Nat}(q b y T C:Term n):Form n:=
  .and (.not (.eq (outerLoopT q b y T C) C0)) (.eq (lenT (outerLoopT q b y T C)) (outerSize q y))
def outerLenF {n:Nat}(q b y T C:Term n):Form n:=.imp (outerFit q y C) (outerGoal q b y T C)
theorem outerSize_zero {n:Nat}(y:Term n):Derives [] (.eq (outerSize C0 y) C1):=by
  exact unary_congr_obj .succ _ _ (eq_trans_obj (binary_congr_left .mul _ _ (lenT y) len_zero_obj)
    (Derives.andL (Derives.andR (numArith_at (lenT y)))))
theorem outerSize_step {n:Nat}{Γ:List (Form n)}(q y:Term n)(hn:Derives Γ (.not (.eq q C0))):
    Derives Γ (.eq (outerSize q y) (addT (outerSize (mspT q C1) y) (lenT y))):=by
  have hl:=Derives.impE (weak0 (len_half_obj q)) hn
  have hm:=eq_trans_obj (binary_congr_left .mul _ _ (lenT y) hl)
    (weak0 (mulSuccLeft_at (lenT (mspT q C1)) (lenT y)))
  exact eq_trans_obj (unary_congr_obj .succ _ _ hm) (eq_symm_object (weak0 (Z2163.addSuccLeft (mulT (lenT (mspT q C1)) (lenT y)) (lenT y))))
theorem outerFit_transport {n:Nat}{Γ:List (Form n)}(q q' y C:Term n)(he:Derives Γ (.eq q q'))
    (h:Derives Γ (outerFit q y C)):Derives Γ (outerFit q' y C):=
  replace_le_left (unary_congr_obj .succ _ _ (unary_congr_obj .succ _ _
    (binary_congr_left .mul _ _ (lenT y) (unary_congr_obj .len _ _ he)))) h
theorem outerGoal_transport {n:Nat}{Γ:List (Form n)}(q q' b y T C:Term n)(he:Derives Γ (.eq q q'))
    (h:Derives Γ (outerGoal q b y T C)):Derives Γ (outerGoal q' b y T C):=by
  have ho:=outerLoop_congr q q' b y T C he
  exact Derives.andI (nonzero_transport _ _ (eq_symm_object ho) (Derives.andL h))
    (eq_trans_obj (eq_symm_object (unary_congr_obj .len _ _ ho)) (eq_trans_obj (Derives.andR h)
      (unary_congr_obj .succ _ _ (binary_congr_left .mul _ _ (lenT y) (unary_congr_obj .len _ _ he)))))
theorem outerLen_base {n:Nat}(b y T C:Term n):Derives [] (outerLenF C0 b y T C):=by
  apply Derives.impI
  let H:=outerFit C0 y C
  have h:Derives [H] H:=Derives.hyp (by simp)
  have hs:Derives [H] (.eq (outerSize C0 y) (lenT C1)):=eq_trans_obj (weak0 (outerSize_zero y)) (eq_symm_object (weak0 (R2169.lenOne (m:=n))))
  have hc:=length_strict_numeric C1 C (replace_le_left (unary_congr_obj .succ _ _ hs) h)
  have he:=outerLoop_zero b y T C hc
  exact Derives.andI (nonzero_transport _ _ he (weak0 (succ_ne_zero_obj C0)))
    (eq_trans_obj (unary_congr_obj .len _ _ he) (eq_symm_object hs))
theorem outerLen_half {n:Nat}(q b y T C:Term n):
    Derives [] (.imp (outerLenF (mspT q C1) b y T C) (outerLenF q b y T C)):=by
  apply Derives.impI;apply Derives.impI
  let v:=mspT q C1
  let Γ:List (Form n):=[outerFit q y C,outerLenF v b y T C]
  have h:Derives Γ (outerFit q y C):=Derives.hyp (by simp [Γ])
  have ih:Derives Γ (outerLenF v b y T C):=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
    have hf:=outerFit_transport q C0 y C he (wcons _ h)
    exact outerGoal_transport C0 q b y T C (eq_symm_object he) (Derives.impE (weak0 (outerLen_base b y T C)) hf)
  · let Δ:List (Form n):=.not (.eq q C0)::Γ
    have hn:Derives Δ (.not (.eq q C0)):=Derives.hyp (by simp [Δ])
    have hs:=outerSize_step q y hn
    have hsum:=replace_le_left (unary_congr_obj .succ _ _ hs) (wcons _ h)
    have hsmall:=Derives.impE (Derives.andR (weak0 (shift_source (outerSize v y) (addT (outerSize v y) (lenT y))) (Γ:=Δ)))
      (weak0 (Derives.andL (addBounds_source (outerSize v y) (lenT y))))
    have hf:Derives Δ (outerFit v y C):=le_trans _ _ _ hsmall hsum
    have hp:=Derives.impE (wcons _ ih) hf
    let a:=outerLoopT v b y T C
    let r:=rowLoopT y v b T a C
    let next:=outerStepT a v b y T C
    have hlen:=binary_congr_left .add _ _ (lenT y) (Derives.andR hp)
    have hrow:Derives Δ (rowFit y a C):=Derives.andI (Derives.andL hp)
      (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hlen)) hsum)
    have hr:=Derives.impE (weak0 (rowLen_at y v b T a C)) hrow
    have he:=weak0 (outerStep_expand a v b y T C) (Γ:=Δ)
    have hnext:Derives Δ (.eq (lenT next) (outerSize q y)):=
      eq_trans_obj (unary_congr_obj .len _ _ he) (eq_trans_obj (Derives.andR hr) (eq_trans_obj hlen (eq_symm_object hs)))
    have hc:=length_strict_numeric next C (replace_le_left (eq_symm_object (unary_congr_obj .succ _ _ hnext)) (wcons _ h))
    have hrec:=outerLoop_half q b y T C hn hc
    exact Derives.andI (nonzero_transport _ _ (eq_trans_obj hrec he) (Derives.andL hr))
      (eq_trans_obj (unary_congr_obj .len _ _ hrec) hnext)
def outerLenO : OpenFormula 5 :=
  .imp (.le (succT (outerSize (.var 0) (.var 2))) (lenT (.var 4)))
    (.and (.not (.eq (outerLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) C0))
      (.eq (lenT (outerLoopT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) (outerSize (.var 0) (.var 2))))
theorem outerLen_sub {n m:Nat}(s:Sub n m)(q b y T C:Term n):
    subst s (outerLenF q b y T C)=outerLenF (substTerm s q) (substTerm s b) (substTerm s y) (substTerm s T) (substTerm s C):=by
  unfold outerLenF outerFit outerGoal outerSize
  simp only [subst,subst_const_zero,subst_succT,subst_lenT,mulT,subst_binary]
  simp only [outerLoopT,substTerm,subst_args5]
theorem outerLen_paid:Derives [] (.all (embedOpen outerLenO)):=by
  have hE:embedOpen outerLenO=outerLenF (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4):=rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction outerLenO)) ?_) ?_
  · unfold pindBase instanceOf;rw [hE,outerLen_sub];exact outerLen_base _ _ _ _
  · apply Derives.allI
    unfold pindParent;rw [hE,outerLen_sub]
    simpa only [substTerm,msT_eq] using outerLen_half (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)
theorem outerLen_at {n:Nat}(q b y T C:Term n):Derives [] (outerLenF q b y T C):=by
  have h:=reopen_first _ outerLen_paid
  change Derives [] (outerLenF (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)) at h
  have hs:=Derives.sub (args5 q b y T C) h
  rw [outerLen_sub] at hs;exact hs

#print axioms outerSize_zero
#print axioms outerSize_step
#print axioms outerLen_base
#print axioms outerLen_half
#print axioms outerLen_at
#print axioms smash_equal_length
#print axioms ones_equal_length
#print axioms capped_equal_length
#print axioms paid_equal_length
#print axioms rowBit_equal_length
#print axioms outerStep_expand
#print axioms outerLoop_zero
#print axioms outerLoop_digit
#print axioms outerLoop_half
end
end R2185
