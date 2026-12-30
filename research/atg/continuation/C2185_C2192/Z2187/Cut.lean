import Carrier
namespace Z2187
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154 Z2155Builder Z2163 Z2171 Z2179
noncomputable section
set_option maxHeartbeats 10000000

def cutStepR {n:Nat} (r p s:Term n):Term n :=
 chooseT (lessT (lenT p) s) (succT (mulT C2 r)) r
def cutStep : Code 3:=.compose (cutStepR (.var 0) (.var 1) (.var 2))
def cutBase : Code 1:=.compose C0
def cutBound : Code 2:=.compose (power (.var 0))
def cutCode : Code 2:=.notation cutBase cutStep cutStep cutBound
def cutAt {n:Nat} (q s:Term n):Term n:=binary cutCode q s

def cutLenF {n:Nat} (r q s:Term n):Form n:=
 .and (.imp (.le (lenT q) s) (.eq (lenT r) (lenT q))) (.imp (.le s (lenT q)) (.eq (lenT r) s))

theorem cutStepEq {n:Nat} (r p s:Term n):Derives [] (.eq (ternary cutStep r p s) (cutStepR r p s)) := by
 have h:=Derives.sub (Fin.cases r (Fin.cases p (fun _=>s))) (Derives.ax (Γ:=[]) (Ax.term (cutStepR (.var 0:Term 3) (.var 1) (.var 2))))
 change Derives [] (.eq (ternary cutStep r p s) (substTerm _ (cutStepR (.var 0:Term 3) (.var 1) (.var 2)))) at h
 have he:substTerm (Fin.cases r (Fin.cases p (fun _=>s))) (cutStepR (.var 0:Term 3) (.var 1) (.var 2))=cutStepR r p s := by
   simp only [cutStepR,chooseT,lessT,negT,mulT,addT,subst_binary,subst_unary,subst_c2,subst_succT,subst_lenT,substTerm]
   rfl
 rw [he] at h;exact h

theorem cutBaseEq {n:Nat} (s:Term n):Derives [] (.eq (unary cutBase s) C0) := by
 have h:=Derives.sub (fun _=>s) (Derives.ax (Γ:=[]) (Ax.term (C0:Term 1)))
 change Derives [] (.eq (unary cutBase s) (substTerm _ (C0:Term 1))) at h
 simpa only [subst_const_zero] using h

theorem cutBoundEq {n:Nat} (q s:Term n):Derives [] (.eq (binary cutBound q s) (power q)) := by
 have h:=Derives.sub (Fin.cases q (fun _=>s)) (Derives.ax (Γ:=[]) (Ax.term (power (.var 0:Term 2))))
 change Derives [] (.eq (binary cutBound q s) (substTerm _ (power (.var 0:Term 2)))) at h
 simpa only [power,smashT,subst_binary,subst_const_one,substTerm] using h

theorem cutLenUpper {n:Nat} {Γ:List (Form n)} (r q s:Term n) (h:Derives Γ (cutLenF r q s)):
 Derives Γ (.le (lenT r) (lenT q)) := by
 apply Derives.orE (weak0 (total_source (lenT q) s))
 · have he:Derives (.le (lenT q) s::Γ) (.le (lenT q) s):=Derives.hyp (by simp)
   exact replace_le_left (eq_symm_object (Derives.impE (wcons _ (Derives.andL h)) he)) (weak0 (refl_source _))
 · have he:Derives (.le s (lenT q)::Γ) (.le s (lenT q)):=Derives.hyp (by simp)
   exact replace_le_left (eq_symm_object (Derives.impE (wcons _ (Derives.andR h)) he)) he

theorem falseLessLe {n:Nat} {Γ:List (Form n)} (a b:Term n) (h:Derives Γ (.eq (lessT a b) C0)):Derives Γ (.le b a) := by
 apply Derives.orE (weak0 (total_source b a))
 · exact Derives.hyp (by simp)
 · let Δ:=.le a b::Γ
   have ha:Derives Δ (.le a b):=Derives.hyp (by simp [Δ])
   apply Derives.orE (weak0 (em_obj (.eq a b)))
   · have he:Derives (.eq a b::Δ) (.eq a b):=Derives.hyp (by simp)
     exact replace_le_left he (weak0 (refl_source _))
   · have hn:Derives (.not (.eq a b)::Δ) (.not (.eq a b)):=Derives.hyp (by simp)
     have hs:=Derives.impE (weak0 (Derives.andR (lessCorrect_source a b))) (Derives.andI (wcons _ ha) hn)
     exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (wcons _ (wcons _ h))) hs))

theorem appendDigitLen {n:Nat} (r:Term n):Derives [] (.eq (lenT (succT (mulT C2 r))) (succT (lenT r))) := by
 have h:=Derives.impE (len_half_obj (succT (mulT C2 r))) (succ_ne_zero_obj _)
 exact eq_trans_obj h (unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ (digit_half_at true (succT (mulT C2 r)) r (Derives.eqRefl _))))

theorem minAtUpper {n:Nat} {Γ:List (Form n)} (r q s:Term n)
 (h:Derives Γ (.eq (lenT r) (lenT q))) (hle:Derives Γ (.le (lenT q) s)):
 Derives Γ (cutLenF r q s) := by
 apply Derives.andI
 · apply Derives.impI;exact wcons _ h
 · apply Derives.impI
   have hs:Derives (.le s (lenT q)::Γ) (.le s (lenT q)):=Derives.hyp (by simp)
   exact eq_trans_obj (wcons _ h) (Derives.impE (weak0 (anti_source _ _)) (Derives.andI (wcons _ hle) hs))

theorem minAtLower {n:Nat} {Γ:List (Form n)} (r q s:Term n)
 (h:Derives Γ (.eq (lenT r) s)) (hle:Derives Γ (.le s (lenT q))):
 Derives Γ (cutLenF r q s) := by
 apply Derives.andI
 · apply Derives.impI
   have hs:Derives (.le (lenT q) s::Γ) (.le (lenT q) s):=Derives.hyp (by simp)
   exact eq_trans_obj (wcons _ h) (Derives.impE (weak0 (anti_source _ _)) (Derives.andI (wcons _ hle) hs))
 · apply Derives.impI;exact wcons _ h

theorem cutStepLength {n:Nat} (r p q s:Term n):
 Derives [] (.imp (.and (cutLenF r p s) (.and (.not (.eq q C0)) (.eq (mspT q C1) p)))
 (cutLenF (cutStepR r p s) q s)) := by
 apply Derives.impI
 let H:Form n:=.and (cutLenF r p s) (.and (.not (.eq q C0)) (.eq (mspT q C1) p))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hlen:=eq_trans_obj (Derives.impE (weak0 (len_half_obj q)) (Derives.andL (Derives.andR hh)))
   (unary_congr_obj .succ _ _ (unary_congr_obj .len _ _ (Derives.andR (Derives.andR hh))))
 apply Derives.orE (weak0 (less_boolean_at (lenT p) s))
 · let Δ:=.eq (lessT (lenT p) s) C0::[H]
   have he:Derives Δ (.eq (lessT (lenT p) s) C0):=Derives.hyp (by simp [Δ])
   have hs:=falseLessLe (lenT p) s he
   have hr:=Derives.impE (Derives.andR (wcons _ (Derives.andL hh))) hs
   have hchoose:=choose_numeric_from false (lessT (lenT p) s) (succT (mulT C2 r)) r he
   have hL:=eq_trans_obj (unary_congr_obj .len _ _ hchoose) hr
   have hLE:=le_trans _ _ _ hs (replace_le_right (eq_symm_object (wcons _ hlen)) (Derives.andL (strict_self_succ (lenT p))))
   exact minAtLower _ q s hL hLE
 · let Δ:=.eq (lessT (lenT p) s) C1::[H]
   have he:Derives Δ (.eq (lessT (lenT p) s) C1):=Derives.hyp (by simp [Δ])
   have hs:=Derives.impE (weak0 (Derives.andL (lessCorrect_source (lenT p) s))) he
   have hr:=Derives.impE (Derives.andL (wcons _ (Derives.andL hh))) (Derives.andL hs)
   have hchoose:=choose_numeric_from true (lessT (lenT p) s) (succT (mulT C2 r)) r he
   have hL:=eq_trans_obj (unary_congr_obj .len _ _ hchoose) (eq_trans_obj (weak0 (appendDigitLen r)) (eq_trans_obj (unary_congr_obj .succ _ _ hr) (eq_symm_object (wcons _ hlen))))
   have hLE:=replace_le_left (eq_symm_object (wcons _ hlen)) (succ_le_intro (lenT p) s (Derives.andL hs) (Derives.andR hs))
   exact minAtUpper _ q s hL hLE

def cargs {n:Nat} (q s:Term n):Sub 2 n:=Fin.cases q (fun _=>s)

theorem subCutY {n:Nat} (q s:Term n) (f:Code 2) (t:Term 2):
 substTerm (cargs q s) (appY f t)=binary f (substTerm (cargs q s) t) s := by
 unfold appY binary cargs
 change Term.app f _=Term.app f _
 congr;funext i;cases i using Fin.cases <;> rfl

theorem subCutStep {n:Nat} (q s:Term n) (f:Code 3) (r p:Term 2):
 substTerm (cargs q s) (appStep f r p)=ternary f (substTerm (cargs q s) r) (substTerm (cargs q s) p) s := by
 unfold appStep ternary cargs
 change Term.app f _=Term.app f _
 congr;funext i;cases i using Fin.cases with
 | zero=>rfl
 | succ i=>cases i using Fin.cases <;> rfl

theorem subCutBase {n:Nat} (q s:Term n):
 substTerm (cargs q s) (appBase cutBase)=unary cutBase s := by
 unfold appBase unary cargs;change Term.app cutBase _=Term.app cutBase _
 rfl

theorem cutZero {n:Nat} (s:Term n):Derives [] (.eq (cutAt C0 s) C0) := by
 have h:Derives [] (embedOpen (.imp (.le (appBase cutBase) (appY cutBound z)) (.eq (appY cutCode z) (appBase cutBase)))) :=
   Derives.ax (Ax.notation cutBase cutStep cutStep cutBound _ (by simp [notationAxioms,cutCode,yVar]))
 have hs:=Derives.sub (cargs C0 s) h
 change Derives [] (.imp (.le (substTerm _ (appBase cutBase)) (substTerm _ (appY cutBound z))) (.eq (substTerm _ (appY cutCode z)) (substTerm _ (appBase cutBase)))) at hs
 simp only [subCutBase,subCutY,subst_zero_hist] at hs
 have hv:=replace_le_left (eq_symm_object (cutBaseEq s)) (zero_le_term (binary cutBound C0 s))
 exact eq_trans_obj (Derives.impE hs hv) (cutBaseEq s)

theorem cutEvenGuard {n:Nat} (p s:Term n):
 Derives [] (.imp (.and (.not (.eq p C0)) (.le (cutStepR (cutAt p s) p s) (power (mulT C2 p))))
  (.eq (cutAt (mulT C2 p) s) (cutStepR (cutAt p s) p s))) := by
 have h:Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z)) (.le (appStep cutStep (appY cutCode (.var 0)) (.var 0)) (appY cutBound (mul two (.var 0)))))
  (.eq (appY cutCode (mul two (.var 0))) (appStep cutStep (appY cutCode (.var 0)) (.var 0))))) :=
   Derives.ax (Ax.notation cutBase cutStep cutStep cutBound _ (by simp [notationAxioms,cutCode,yVar]))
 have hs:=Derives.sub (cargs p s) h
 change Derives [] (.imp (.and (.not (.eq (substTerm _ (.var 0)) (substTerm _ z))) (.le (substTerm _ (appStep cutStep (appY cutCode (.var 0)) (.var 0))) (substTerm _ (appY cutBound (mul two (.var 0)))))) (.eq (substTerm _ (appY cutCode (mul two (.var 0)))) (substTerm _ (appStep cutStep (appY cutCode (.var 0)) (.var 0))))) at hs
 simp only [subCutStep,subCutY,subst_zero_hist,subst_mul_hist,subst_two_hist,substTerm] at hs
 rw [←mulT_eq] at hs
 change Derives [] (.imp (.and (.not (.eq p C0)) (.le (ternary cutStep (cutAt p s) p s) (binary cutBound (mulT C2 p) s))) (.eq (cutAt (mulT C2 p) s) (ternary cutStep (cutAt p s) p s))) at hs
 apply Derives.impI
 let H:Form n:=.and (.not (.eq p C0)) (.le (cutStepR (cutAt p s) p s) (power (mulT C2 p)))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have he:=weak0 (cutStepEq (cutAt p s) p s) (Γ:=[H])
 have hb:=weak0 (cutBoundEq (mulT C2 p) s) (Γ:=[H])
 have hc:=replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object he) (Derives.andR hh))
 exact eq_trans_obj (Derives.impE (weak0 hs) (Derives.andI (Derives.andL hh) hc)) he

theorem cutOddGuard {n:Nat} (p s:Term n):
 Derives [] (.imp (.le (cutStepR (cutAt p s) p s) (power (succT (mulT C2 p))))
  (.eq (cutAt (succT (mulT C2 p)) s) (cutStepR (cutAt p s) p s))) := by
 have h:Derives [] (embedOpen (.imp (.le (appStep cutStep (appY cutCode (.var 0)) (.var 0)) (appY cutBound (succ (mul two (.var 0)))))
  (.eq (appY cutCode (succ (mul two (.var 0)))) (appStep cutStep (appY cutCode (.var 0)) (.var 0))))) :=
   Derives.ax (Ax.notation cutBase cutStep cutStep cutBound _ (by simp [notationAxioms,cutCode,yVar]))
 have hs:=Derives.sub (cargs p s) h
 change Derives [] (.imp (.le (substTerm _ (appStep cutStep (appY cutCode (.var 0)) (.var 0))) (substTerm _ (appY cutBound (succ (mul two (.var 0)))))) (.eq (substTerm _ (appY cutCode (succ (mul two (.var 0))))) (substTerm _ (appStep cutStep (appY cutCode (.var 0)) (.var 0))))) at hs
 have hsucc (t:Term 2):substTerm (cargs p s) (succ t)=succ (substTerm (cargs p s) t) :=rfl
 simp only [subCutStep,subCutY,hsucc,subst_mul_hist,subst_two_hist,substTerm] at hs
 rw [←mulT_eq] at hs
 change Derives [] (.imp (.le (ternary cutStep (cutAt p s) p s) (binary cutBound (succT (mulT C2 p)) s)) (.eq (cutAt (succT (mulT C2 p)) s) (ternary cutStep (cutAt p s) p s))) at hs
 apply Derives.impI
 let H:Form n:=.le (cutStepR (cutAt p s) p s) (power (succT (mulT C2 p)))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have he:=weak0 (cutStepEq (cutAt p s) p s) (Γ:=[H])
 have hb:=weak0 (cutBoundEq (succT (mulT C2 p)) s) (Γ:=[H])
 exact eq_trans_obj (Derives.impE (weak0 hs) (replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object he) hh))) he

theorem cutLenTransport {n:Nat} {Γ:List (Form n)} (r r' q s:Term n)
 (he:Derives Γ (.eq r r')) (h:Derives Γ (cutLenF r q s)):Derives Γ (cutLenF r' q s) := by
 apply Derives.andI <;> apply Derives.impI
 · exact eq_trans_obj (eq_symm_object (unary_congr_obj .len _ _ (wcons _ he))) (Derives.impE (wcons _ (Derives.andL h)) (Derives.hyp (by simp)))
 · exact eq_trans_obj (eq_symm_object (unary_congr_obj .len _ _ (wcons _ he))) (Derives.impE (wcons _ (Derives.andR h)) (Derives.hyp (by simp)))

theorem cutRec {n:Nat} (q s:Term n):
 Derives [] (.imp (.and (.not (.eq q C0)) (cutLenF (cutAt (mspT q C1) s) (mspT q C1) s))
  (cutLenF (cutAt q s) q s)) := by
 apply Derives.impI
 let p:=mspT q C1
 let r:=cutAt p s
 let R:=cutStepR r p s
 let H:Form n:=.and (.not (.eq q C0)) (cutLenF r p s)
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hf:=Derives.impE (weak0 (cutStepLength r p q s)) (Derives.andI (Derives.andR hh) (Derives.andI (Derives.andL hh) (Derives.eqRefl _)))
 have hc:=Derives.andL (Derives.impE (weak0 (length_fit_smash q R)) (cutLenUpper R q s hf))
 have hp:Derives [] (.or (.eq q (mulT C2 p)) (.eq q (succT (mulT C2 p)))):=by simpa only [msT_eq,mulT_eq,p] using parity_obj q
 have hEq:Derives [H] (.eq (cutAt q s) R):=by
   apply Derives.orE (weak0 hp)
   · let e:=mulT C2 p
     let Δ:List (Form n):=[.eq q e,H]
     have he:Derives Δ (.eq q e):=Derives.hyp (by simp [Δ])
     have hn:Derives Δ (.not (.eq p C0)):=by
       apply Derives.notI
       have hz:Derives (.eq p C0::Δ) (.eq p C0):=Derives.hyp (by simp)
       have hm:=eq_trans_obj (binary_congr_right .mul C2 p C0 hz) (weak0 (mul_zero_obj C2))
       exact Derives.notE (wcons _ (wcons _ (Derives.andL hh))) (eq_trans_obj (wcons _ he) hm)
     have hcap:=replace_le_right (binary_congr_left .smash _ _ C1 he) (wcons _ hc)
     exact eq_trans_obj (binary_congr_left cutCode _ _ s he) (Derives.impE (weak0 (cutEvenGuard p s)) (Derives.andI hn hcap))
   · let e:=succT (mulT C2 p)
     let Δ:List (Form n):=[.eq q e,H]
     have he:Derives Δ (.eq q e):=Derives.hyp (by simp [Δ])
     have hcap:=replace_le_right (binary_congr_left .smash _ _ C1 he) (wcons _ hc)
     exact eq_trans_obj (binary_congr_left cutCode _ _ s he) (Derives.impE (weak0 (cutOddGuard p s)) hcap)
 exact cutLenTransport _ _ q s (eq_symm_object hEq) hf

def cutInv {n:Nat} (q s:Term n):Form n:=cutLenF (cutAt q s) q s
def cutOpen : OpenFormula 2:=.and
  (.imp (.le (lenT (.var 0)) (.var 1)) (.eq (lenT (cutAt (.var 0) (.var 1))) (lenT (.var 0))))
  (.imp (.le (.var 1) (lenT (.var 0))) (.eq (lenT (cutAt (.var 0) (.var 1))) (.var 1)))

theorem cutInvSub {n m:Nat} (f:Sub n m) (q s:Term n):
 subst f (cutInv q s)=cutInv (substTerm f q) (substTerm f s) := by
 simp only [cutInv,cutLenF,cutAt,subst,subst_binary,subst_lenT]

theorem cutInvBase {n:Nat} (s:Term n):Derives [] (cutInv C0 s) := by
 have h:=unary_congr_obj .len _ _ (cutZero s)
 exact minAtUpper _ C0 s h (replace_le_left (eq_symm_object len_zero_obj) (zero_le_term _))

theorem cutInvHalf {n:Nat} (q s:Term n):Derives [] (.imp (cutInv (mspT q C1) s) (cutInv q s)) := by
 apply Derives.impI
 let H:=cutInv (mspT q C1) s
 have hh:Derives [H] H:=Derives.hyp (by simp)
 apply Derives.orE (weak0 (em_obj (.eq q C0)))
 · have hz:Derives (.eq q C0::[H]) (.eq q C0):=Derives.hyp (by simp)
   have he:=eq_trans_obj (binary_congr_left cutCode _ _ s hz) (weak0 (cutZero s))
   have hL:=eq_trans_obj (unary_congr_obj .len _ _ he) (eq_symm_object (unary_congr_obj .len _ _ hz))
   have hle:=replace_le_left (eq_symm_object (eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj))) (weak0 (zero_le_term s))
   exact minAtUpper _ q s hL hle
 · have hn:Derives (.not (.eq q C0)::[H]) (.not (.eq q C0)):=Derives.hyp (by simp)
   exact Derives.impE (weak0 (cutRec q s)) (Derives.andI hn (wcons _ hh))

theorem cutClosed:Derives [] (.all (embedOpen cutOpen)) := by
 have hE:embedOpen cutOpen=cutInv (.var 0:Term 2) (.var 1):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction cutOpen)) ?_) ?_
 · unfold pindBase instanceOf;rw [hE,cutInvSub];exact cutInvBase (.var 0:Term 1)
 · apply Derives.allI;unfold pindParent;rw [hE,cutInvSub];simpa only [substTerm,msT_eq] using cutInvHalf (.var 0:Term 2) (.var 1)

theorem cutCorrect {n:Nat} (q s:Term n):Derives [] (cutInv q s) := by
 have h:=reopen_first _ cutClosed
 change Derives [] (cutInv (.var 0:Term 2) (.var 1)) at h
 have hs:=Derives.sub (cargs q s) h
 rw [List.map_nil,cutInvSub] at hs
 exact hs

theorem paidBirthCarrier {n:Nat} (q s:Term n):Derives [] (.imp (.le s (lenT q)) (.eq (lenT (cutAt q s)) s)) :=
 Derives.andR (cutCorrect q s)

theorem numericBirth {n:Nat} (q s nc A pw plan i:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.and (.le s (lenT q)) (strictF i (addT (lenT nc) s))))
 (.eq (bitT (extendAt q nc A pw plan) i) (bitT (extendAt (cutAt q s) nc A pw plan) i))) := by
 apply Derives.impI
 let b:=cutAt q s
 let H:Form n:=.and (initialFit nc A) (.and (.le s (lenT q)) (strictF i (addT (lenT nc) s)))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hL:=Derives.impE (weak0 (paidBirthCarrier q s)) (Derives.andL (Derives.andR hh))
 have hB:=replace_le_left (eq_symm_object hL) (Derives.andL (Derives.andR hh))
 have hK:=binary_congr_right .add (lenT nc) _ _ (eq_symm_object hL)
 have hi:=strict_transport _ _ _ _ (Derives.eqRefl _) hK (Derives.andR (Derives.andR hh))
 exact Derives.impE (Derives.impE (weak0 (birthPersist q b nc A pw plan i)) (Derives.andL hh)) (Derives.andI hB hi)

theorem planAtCongr {n:Nat} {Γ:List (Form n)} (pw plan j k f:Term n)
 (h:Derives Γ (.eq j k)):Derives Γ (.eq (planAt pw plan j f) (planAt pw plan k f)) := by
 unfold planAt sliceT
 have h1:=binary_congr_left .add _ _ f (binary_congr_right .mul C3 _ _ h)
 have h2:=binary_congr_right .mul (lenT pw) _ _ h1
 exact binary_congr_right lowCode pw _ _ (binary_congr_right .msp plan _ _ h2)

def numericGatePrem {n:Nat} (q j nc A pw plan:Term n):Form n:=
 .and (initialFit nc A) (.and (.le (succT j) (lenT q))
 (.and (strictF (planAt pw plan j C1) (addT (lenT nc) j))
       (strictF (planAt pw plan j C2) (addT (lenT nc) j))))
def numericGateEq {n:Nat} (q j nc A pw plan:Term n):Form n:=
 .eq (bitT (extendAt q nc A pw plan) (addT (lenT nc) j))
 (gateValue pw plan j (extendAt q nc A pw plan))

theorem numericGate {n:Nat} (q j nc A pw plan:Term n):
 Derives [] (.imp (numericGatePrem q j nc A pw plan) (numericGateEq q j nc A pw plan)) := by
 apply Derives.impI
 let b:=cutAt q (succT j)
 let p:=mspT b C1
 let H:=numericGatePrem q j nc A pw plan
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hs:=Derives.andL (Derives.andR hh)
 have hb:=Derives.impE (weak0 (paidBirthCarrier q (succT j))) hs
 have hn:Derives [H] (.not (.eq b C0)):=by
   apply Derives.notI
   have hz:Derives (.eq b C0::[H]) (.eq b C0):=Derives.hyp (by simp)
   have he:=eq_trans_obj (eq_symm_object (wcons _ hb)) (eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj))
   exact Derives.notE (weak0 (succ_ne_zero_obj j)) he
 have hl:=Derives.impE (weak0 (len_half_obj b)) hn
 have hp:=succ_inj_source _ _ (eq_trans_obj (eq_symm_object hb) hl)
 have hxy:=Derives.andR (Derives.andR hh)
 have hK:=binary_congr_right .add (lenT nc) _ _ hp
 have hx:=strict_transport _ _ _ _ (planAtCongr pw plan j (lenT p) C1 hp) hK (Derives.andL hxy)
 have hy:=strict_transport _ _ _ _ (planAtCongr pw plan j (lenT p) C2 hp) hK (Derives.andR hxy)
 have hB:=replace_le_left (eq_symm_object hb) hs
 have hgate:=Derives.impE (weak0 (bornGate q b nc A pw plan)) (Derives.andI (Derives.andL hh) (Derives.andI hn (Derives.andI hB (Derives.andI hx hy))))
 have hZ:=unary_congr_obj bit0Code _ _ (binary_congr_right .msp (extendAt q nc A pw plan) _ _ hK)
 exact eq_trans_obj hZ (eq_trans_obj hgate (gateCongrJ pw plan (lenT p) j (extendAt q nc A pw plan) (eq_symm_object hp)))

theorem numericMetadataBirth {n:Nat} (q nc A pw plan i bw births:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.and (.le (sliceT bw births i) (lenT q)) (strictF i (addT (lenT nc) (sliceT bw births i)))))
 (.eq (bitT (extendAt q nc A pw plan) i) (bitT (extendAt (cutAt q (sliceT bw births i)) nc A pw plan) i))) :=
 numericBirth q (sliceT bw births i) nc A pw plan i

theorem archivePaidBirth (q s:Term 2):Archived.PrintedProvable
 (Archived.closeAll (.imp (.le s (lenT q)) (.eq (lenT (cutAt q s)) s))) :=
 exact_archived_transfer _ (paidBirthCarrier q s)
theorem archiveNumericGate (q j nc A pw plan:Term 6):Archived.PrintedProvable
 (Archived.closeAll (.imp (numericGatePrem q j nc A pw plan) (numericGateEq q j nc A pw plan))) :=
 exact_archived_transfer _ (numericGate q j nc A pw plan)

def tiny {n:Nat} :Nat→Term n
| 0=>C0
| k+1=>succT (tiny k)

theorem tinyNe {n:Nat} (a b:Nat) (h:a≠b):Derives [] (.not (.eq (tiny a:Term n) (tiny b))) := by
 induction a generalizing b with
 | zero=>
   cases b with
   | zero=>exact False.elim (h rfl)
   | succ b=>
     apply Derives.notI
     have he:Derives [.eq (tiny 0:Term n) (tiny (b+1))] (.eq (tiny 0:Term n) (tiny (b+1))):=Derives.hyp (by simp)
     exact Derives.notE (weak0 (succ_ne_zero_obj (tiny b))) (eq_symm_object he)
 | succ a ih=>
   cases b with
   | zero=>exact succ_ne_zero_obj (tiny a)
   | succ b=>
     have h':a≠b:=by intro e;apply h; rw [e]
     apply Derives.notI
     have he:Derives [.eq (tiny (a+1):Term n) (tiny (b+1))] (.eq (tiny (a+1):Term n) (tiny (b+1))):=Derives.hyp (by simp)
     exact Derives.notE (weak0 (ih b h')) (succ_inj_source (tiny a) (tiny b) he)

theorem tagSelect {n:Nat} {Γ:List (Form n)} (tag:Term n) (a b:Nat)
 (h:Derives Γ (.eq tag (tiny a))):
 Derives Γ (.eq (eqT tag (tiny b)) (cv (Nat.beq a b))) := by
 cases hb:(Nat.beq a b) with
 | true=>
   have e:a=b:=Nat.eq_of_beq_eq_true hb
   rw [←e]
   exact Derives.impE (weak0 (Derives.andR (eqCorrect_source tag (tiny a)))) h
 | false=>
   have e:a≠b:=by
     intro he
     subst b
     rw [show (Nat.beq a a)=true from Nat.beq_refl a] at hb
     exact Bool.noConfusion hb
   have hn:Derives Γ (.not (.eq tag (tiny b))):=by
     apply Derives.notI
     have hb:Derives (.eq tag (tiny b)::Γ) (.eq tag (tiny b)):=Derives.hyp (List.Mem.head _)
     exact Derives.notE (weak0 (tinyNe a b e)) (eq_trans_obj (eq_symm_object (wcons _ h)) hb)
   exact eqCode_false_neq tag (tiny b) hn

theorem gateTagZero {n:Nat} {Γ:List (Form n)} (pw plan j r:Term n)
 (h:Derives Γ (.eq (planAt pw plan j C0) C0)):
 Derives Γ (.eq (gateValue pw plan j r) C0) := by
 unfold gateValue
 let T:=planAt pw plan j C0
 let X:=bitT r (planAt pw plan j C1)
 let Y:=bitT r (planAt pw plan j C2)
 have h1:Derives Γ (.eq (eqT T C1) C0):=tagSelect T 0 1 h
 have h2:Derives Γ (.eq (eqT T C2) C0):=tagSelect T 0 2 h
 have h3:Derives Γ (.eq (eqT T C3) C0):=tagSelect T 0 3 h
 exact eq_trans_obj (choose_numeric_from false _ _ _ h1) (eq_trans_obj (choose_numeric_from false _ _ _ h2) (choose_numeric_from false _ _ _ h3))

theorem gateTagOne {n:Nat} {Γ:List (Form n)} (pw plan j r:Term n)
 (h:Derives Γ (.eq (planAt pw plan j C0) C1)):
 Derives Γ (.eq (gateValue pw plan j r) C1) := by
 unfold gateValue
 exact choose_numeric_from true _ _ _ (tagSelect (planAt pw plan j C0) 1 1 h)

theorem gateTagTwo {n:Nat} {Γ:List (Form n)} (pw plan j r:Term n)
 (h:Derives Γ (.eq (planAt pw plan j C0) C2)):
 Derives Γ (.eq (gateValue pw plan j r) (mulT (bitT r (planAt pw plan j C1)) (bitT r (planAt pw plan j C2)))) := by
 unfold gateValue
 exact eq_trans_obj (choose_numeric_from false _ _ _ (tagSelect (planAt pw plan j C0) 2 1 h))
   (choose_numeric_from true _ _ _ (tagSelect (planAt pw plan j C0) 2 2 h))

theorem gateTagThree {n:Nat} {Γ:List (Form n)} (pw plan j r:Term n)
 (h:Derives Γ (.eq (planAt pw plan j C0) C3)):
 Derives Γ (.eq (gateValue pw plan j r) (xorT (bitT r (planAt pw plan j C1)) (bitT r (planAt pw plan j C2)))) := by
 unfold gateValue
 exact eq_trans_obj (choose_numeric_from false _ _ _ (tagSelect (planAt pw plan j C0) 3 1 h))
   (eq_trans_obj (choose_numeric_from false _ _ _ (tagSelect (planAt pw plan j C0) 3 2 h))
   (choose_numeric_from true _ _ _ (tagSelect (planAt pw plan j C0) 3 3 h)))

theorem numericOutput {n:Nat} (q j nc A pw plan:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.le (succT j) (lenT q)))
  (.eq (bitT (extendAt q nc A pw plan) (addT (lenT nc) j))
       (gateValue pw plan j (extendAt (mspT (cutAt q (succT j)) C1) nc A pw plan)))) := by
 apply Derives.impI
 let b:=cutAt q (succT j)
 let p:=mspT b C1
 let H:Form n:=.and (initialFit nc A) (.le (succT j) (lenT q))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hL:=Derives.impE (weak0 (paidBirthCarrier q (succT j))) (Derives.andR hh)
 have hn:Derives [H] (.not (.eq b C0)) :=by
   apply Derives.notI
   have hz:Derives (.eq b C0::[H]) (.eq b C0):=Derives.hyp (by simp)
   have he:=eq_trans_obj (eq_symm_object (wcons _ hL)) (eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj))
   exact Derives.notE (weak0 (succ_ne_zero_obj j)) he
 have hl:=Derives.impE (weak0 (len_half_obj b)) hn
 have hp:=succ_inj_source _ _ (eq_trans_obj (eq_symm_object hL) hl)
 have hB:=replace_le_left (eq_symm_object hL) (Derives.andR hh)
 have hK:=binary_congr_right .add (lenT nc) _ _ hp
 have hz:=Derives.impE (weak0 (nextPos nc p b)) (Derives.andI hn (Derives.eqRefl _))
 have hstrict:=strict_transport (pos nc p) (succT (pos nc p)) (pos nc p) (pos nc b) (Derives.eqRefl _) (eq_symm_object hz) (strict_self_succ _)
 have hbit:=Derives.impE (Derives.impE (weak0 (birthPersist q b nc A pw plan (pos nc p))) (Derives.andL hh)) (Derives.andI hB hstrict)
 have hnew:=Derives.impE (weak0 (generatorNew b nc A pw plan)) (Derives.andI (Derives.andL hh) hn)
 have hidx:=unary_congr_obj bit0Code _ _ (binary_congr_right .msp (extendAt q nc A pw plan) _ _ hK)
 exact eq_trans_obj hidx (eq_trans_obj hbit (eq_trans_obj hnew (gateCongrJ pw plan (lenT p) j (extendAt p nc A pw plan) (eq_symm_object hp))))

open Z2147

def birthIndex {n:Nat} (q s:Term n):Term n:=lenT (mspT (cutAt q s) C1)

theorem birthIndexPaid {n:Nat} (q s:Term n):
 Derives [] (.imp (.and (.not (.eq s C0)) (.le s (lenT q))) (.eq (succT (birthIndex q s)) s)) := by
 apply Derives.impI
 let H:Form n:=.and (.not (.eq s C0)) (.le s (lenT q))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hb:=Derives.impE (weak0 (paidBirthCarrier q s)) (Derives.andR hh)
 have hn:Derives [H] (.not (.eq (cutAt q s) C0)):=by
   apply Derives.notI
   have hz:Derives (.eq (cutAt q s) C0::[H]) (.eq (cutAt q s) C0):=Derives.hyp (by simp)
   exact Derives.notE (wcons _ (Derives.andL hh)) (eq_trans_obj (eq_symm_object (wcons _ hb)) (eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj)))
 exact eq_trans_obj (eq_symm_object (Derives.impE (weak0 (len_half_obj (cutAt q s))) hn)) hb

def gateTag {n:Nat} (g:GateClause):Term n:=if g.isXor then C3 else C2

theorem gateValueTag {n:Nat} {Γ:List (Form n)} (g:GateClause) (pw plan j r:Term n)
 (h:Derives Γ (.eq (planAt pw plan j C0) (gateTag g))):
 Derives Γ (.eq (gateValue pw plan j r)
 (gateTerm g (bitT r (planAt pw plan j C1)) (bitT r (planAt pw plan j C2)))) := by
 cases g <;> first | exact gateTagTwo _ _ _ _ h | exact gateTagThree _ _ _ _ h

def numericGateClausePrem {n:Nat} (g:GateClause) (q j nc A pw plan mask:Term n):Form n:=
 .and (numericGatePrem q j nc A pw plan)
 (.and (.eq (planAt pw plan j C0) (gateTag g))
 (members mask (gateLits g (planAt pw plan j C1) (planAt pw plan j C2) (addT (lenT nc) j))))

theorem numericGateClause {n:Nat} (g:GateClause) (q j nc A pw plan mask:Term n):
 Derives [] (.imp (numericGateClausePrem g q j nc A pw plan mask)
 (sat1F mask (extendAt q nc A pw plan))) := by
 apply Derives.impI
 let H:=numericGateClausePrem g q j nc A pw plan mask
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have he:=Derives.impE (weak0 (numericGate q j nc A pw plan)) (Derives.andL hh)
 have hv:=gateValueTag g pw plan j (extendAt q nc A pw plan) (Derives.andL (Derives.andR hh))
 exact Derives.impE (weak0 (gate_clause_source g (planAt pw plan j C1) (planAt pw plan j C2) (addT (lenT nc) j) (extendAt q nc A pw plan) mask))
   (Derives.andI (eq_trans_obj he hv) (Derives.andR (Derives.andR hh)))

def numericConstPrem {n:Nat} (e:Bool) (q j nc A pw plan mask:Term n):Form n:=
 .and (initialFit nc A) (.and (.le (succT j) (lenT q))
 (.and (.eq (planAt pw plan j C0) (cv e))
 (litMember mask (addT (lenT nc) j) e)))

theorem numericConstClause {n:Nat} (e:Bool) (q j nc A pw plan mask:Term n):
 Derives [] (.imp (numericConstPrem e q j nc A pw plan mask) (sat1F mask (extendAt q nc A pw plan))) := by
 apply Derives.impI
 let H:=numericConstPrem e q j nc A pw plan mask
 have hh:Derives [H] H:=Derives.hyp (by simp)
 let r:=extendAt (mspT (cutAt q (succT j)) C1) nc A pw plan
 have he:=Derives.impE (weak0 (numericOutput q j nc A pw plan)) (Derives.andI (Derives.andL hh) (Derives.andL (Derives.andR hh)))
 have hv:Derives [H] (.eq (gateValue pw plan j r) (cv e)):=by
   cases e
   · exact gateTagZero pw plan j r (Derives.andL (Derives.andR (Derives.andR hh)))
   · exact gateTagOne pw plan j r (Derives.andL (Derives.andR (Derives.andR hh)))
 exact Derives.impE (weak0 (constant_clause_source e (addT (lenT nc) j) (extendAt q nc A pw plan) mask))
  (Derives.andI (eq_trans_obj he hv) (Derives.andR (Derives.andR (Derives.andR hh))))

def rawShape {n:Nat} (nc A mask old:Term n):Form n:=
 .and (.eq mask old) (.and (sat1F old A) (strictF (mspT (witScanT old old A) C1) (lenT nc)))
def constShape {n:Nat} (e:Bool) (q s nc pw plan mask:Term n):Form n:=
 let j:=birthIndex q s
 .and (.not (.eq s C0)) (.and (.le s (lenT q))
 (.and (.eq (planAt pw plan j C0) (cv e)) (litMember mask (addT (lenT nc) j) e)))
def gateShape {n:Nat} (g:GateClause) (q s nc pw plan mask:Term n):Form n:=
 let j:=birthIndex q s
 let z:=addT (lenT nc) j
 .and (.not (.eq s C0)) (.and (.le s (lenT q))
 (.and (.and (strictF (planAt pw plan j C1) z) (strictF (planAt pw plan j C2) z))
 (.and (.eq (planAt pw plan j C0) (gateTag g))
 (members mask (gateLits g (planAt pw plan j C1) (planAt pw plan j C2) z)))))

theorem constShapeSat {n:Nat} (e:Bool) (q s nc A pw plan mask:Term n):
 Derives [] (.imp (.and (initialFit nc A) (constShape e q s nc pw plan mask)) (sat1F mask (extendAt q nc A pw plan))) := by
 apply Derives.impI
 let H:Form n:=.and (initialFit nc A) (constShape e q s nc pw plan mask)
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hs:=Derives.andR hh
 have hPaid:=Derives.impE (weak0 (birthIndexPaid q s)) (Derives.andI (Derives.andL hs) (Derives.andL (Derives.andR hs)))
 have hle:=replace_le_left (eq_symm_object hPaid) (Derives.andL (Derives.andR hs))
 exact Derives.impE (weak0 (numericConstClause e q (birthIndex q s) nc A pw plan mask))
  (Derives.andI (Derives.andL hh) (Derives.andI hle (Derives.andR (Derives.andR hs))))

theorem gateShapeSat {n:Nat} (g:GateClause) (q s nc A pw plan mask:Term n):
 Derives [] (.imp (.and (initialFit nc A) (gateShape g q s nc pw plan mask)) (sat1F mask (extendAt q nc A pw plan))) := by
 apply Derives.impI
 let H:Form n:=.and (initialFit nc A) (gateShape g q s nc pw plan mask)
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hs:=Derives.andR hh
 have hPaid:=Derives.impE (weak0 (birthIndexPaid q s)) (Derives.andI (Derives.andL hs) (Derives.andL (Derives.andR hs)))
 have hle:=replace_le_left (eq_symm_object hPaid) (Derives.andL (Derives.andR hs))
 have hnum:=Derives.andI (Derives.andL hh) (Derives.andI hle (Derives.andL (Derives.andR (Derives.andR hs))))
 exact Derives.impE (weak0 (numericGateClause g q (birthIndex q s) nc A pw plan mask))
  (Derives.andI hnum (Derives.andR (Derives.andR (Derives.andR hs))))

def generatedShapes {n:Nat} (q s nc A pw plan mask old:Term n):List (Form n):=
 rawShape nc A mask old :: constShape false q s nc pw plan mask :: constShape true q s nc pw plan mask ::
 allGateKinds.map (fun g=>gateShape g q s nc pw plan mask)

theorem anyForm_ctx {n:Nat} {Γ:List (Form n)} (ls:List (Form n)) (F:Form n)
 (h:Derives Γ (anyForm ls)) (hs:∀ f∈ls,Derives Γ (.imp f F)):Derives Γ F := by
 induction ls generalizing Γ with
 | nil=>exact Derives.falseE h
 | cons f fs ih=>
   apply Derives.orE h
   · exact Derives.impE (wcons _ (hs f (by simp))) (Derives.hyp (by simp))
   · exact ih (Derives.hyp (by simp)) (fun g hg=>wcons _ (hs g (by simp[hg])))

theorem generatedShapesSat {n:Nat} (q s nc A pw plan mask old:Term n):
 Derives [] (.imp (.and (initialFit nc A) (anyForm (generatedShapes q s nc A pw plan mask old))) (sat1F mask (extendAt q nc A pw plan))) := by
 apply Derives.impI
 let H:Form n:=.and (initialFit nc A) (anyForm (generatedShapes q s nc A pw plan mask old))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 apply anyForm_ctx (generatedShapes q s nc A pw plan mask old) _ (Derives.andR hh)
 intro f hf
 simp only [generatedShapes,List.mem_cons] at hf
 rcases hf with h|h|h|h
 · subst f;apply Derives.impI
   have hr:Derives [rawShape nc A mask old,H] (rawShape nc A mask old):=Derives.hyp (by simp)
   exact Derives.impE (weak0 (directRaw q nc A pw plan mask old)) (Derives.andI (wcons _ (Derives.andL hh)) hr)
 · subst f;apply Derives.impI
   exact Derives.impE (weak0 (constShapeSat false q s nc A pw plan mask)) (Derives.andI (wcons _ (Derives.andL hh)) (Derives.hyp (by simp)))
 · subst f;apply Derives.impI
   exact Derives.impE (weak0 (constShapeSat true q s nc A pw plan mask)) (Derives.andI (wcons _ (Derives.andL hh)) (Derives.hyp (by simp)))
 · obtain ⟨g,_,rfl⟩:=List.mem_map.mp h
   apply Derives.impI
   exact Derives.impE (weak0 (gateShapeSat g q s nc A pw plan mask)) (Derives.andI (wcons _ (Derives.andL hh)) (Derives.hyp (by simp)))

-- Original Z2155 metadata layout: 4 fields per base row, first numeric
-- birth stage. Gate variables are recovered directly from original plan.
def infoBirth {n:Nat} (iw info i:Term n):Term n:=
 sliceT iw info (mulT (succT C3) i)

def generatedCoverageBody {n:Nat} (bc w base oldW oldPack iw info q nc A pw plan:Term n):Form (n+1):=
 let i:Term (n+1):=.var 0
 let mask:=sliceT (weaken w) (weaken base) i
 let old:=sliceT (weaken oldW) (weaken oldPack) i
 let s:=infoBirth (weaken iw) (weaken info) i
 .imp (strictF i (lenT (weaken bc)))
 (anyForm (generatedShapes (weaken q) s (weaken nc) (weaken A) (weaken pw) (weaken plan) mask old))

theorem initialFit_up {n:Nat} (nc A:Term n):up (initialFit nc A)=initialFit (weaken nc) (weaken A) := by
 unfold up initialFit
 simp only [subst,mspT,subst_binary,subst_lenT,subst_const_zero,subst_shift_weaken]

theorem extendAt_weaken {n:Nat} (q nc A pw plan:Term n):
 weaken (extendAt q nc A pw plan)=extendAt (weaken q) (weaken nc) (weaken A) (weaken pw) (weaken plan) := by
 rw [←subst_shift_weaken,subExtend]
 simp only [subst_shift_weaken]

theorem generatedBaseAll {n:Nat} (bc w base oldW oldPack iw info q nc A pw plan:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan)))
 (D2146.numericBaseAll bc w base (extendAt q nc A pw plan))) := by
 apply Derives.impI;apply Derives.allI;apply Derives.impI
 let i:Term (n+1):=.var 0
 let L:=strictF i (lenT (weaken bc))
 let H:Form n:=.and (initialFit nc A) (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan))
 let Γ:List (Form (n+1)):=[L,up H]
 have hh:Derives Γ (up H):=Derives.hyp (by simp [Γ])
 have hh':Derives Γ (.and (up (initialFit nc A)) (up (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan)))):=hh
 have hf:=Derives.andL hh'
 rw [initialFit_up] at hf
 have hc:=universal_up_at_var (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan) (Derives.andR hh')
 have hi:Derives Γ L:=Derives.hyp (by simp [Γ])
 have h:=Derives.impE hc hi
 change Derives Γ (sat1F (sliceT (weaken w) (weaken base) i) (weaken (extendAt q nc A pw plan)))
 rw [extendAt_weaken]
 exact Derives.impE (weak0 (generatedShapesSat (weaken q) (infoBirth (weaken iw) (weaken info) i) (weaken nc) (weaken A) (weaken pw) (weaken plan) (sliceT (weaken w) (weaken base) i) (sliceT (weaken oldW) (weaken oldPack) i))) (Derives.andI hf h)

theorem archiveGeneratedBaseAll (bc w base oldW oldPack iw info q nc A pw plan:Term 12):
 Archived.PrintedProvable (Archived.closeAll (.imp (.and (initialFit nc A) (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan)))
 (D2146.numericBaseAll bc w base (extendAt q nc A pw plan)))) :=
 exact_archived_transfer _ (generatedBaseAll bc w base oldW oldPack iw info q nc A pw plan)

theorem generatedReceiptRefutes {n:Nat} (p gc c w base bc rows cap gs oldW oldPack iw info q nc A pw plan:Term n):
 Derives [] (.imp (D2146.receiptHead p gc c w base bc rows cap gs)
  (.not (.and (initialFit nc A) (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan))))) := by
 apply Derives.impI;apply Derives.notI
 let H:=D2146.receiptHead p gc c w base bc rows cap gs
 let B:Form n:=.and (initialFit nc A) (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan))
 have hh:Derives [B,H] H:=Derives.hyp (by simp)
 have hb:Derives [B,H] B:=Derives.hyp (by simp)
 have hbase:=Derives.impE (weak0 (generatedBaseAll bc w base oldW oldPack iw info q nc A pw plan)) hb
 have hn:=Derives.impE (weak0 (D2146.receiptRefutes_source p gc c w base bc rows cap gs (extendAt q nc A pw plan))) hh
 exact Derives.notE hn hbase

theorem archiveGeneratedReceipt (p gc c w base bc rows cap gs oldW oldPack iw info q nc A pw plan:Term 18):
 Archived.PrintedProvable (Archived.closeAll (.imp (D2146.receiptHead p gc c w base bc rows cap gs)
  (.not (.and (initialFit nc A) (.all (generatedCoverageBody bc w base oldW oldPack iw info q nc A pw plan)))))) :=
 exact_archived_transfer _ (generatedReceiptRefutes p gc c w base bc rows cap gs oldW oldPack iw info q nc A pw plan)

#print axioms cutStepEq
#print axioms cutBaseEq
#print axioms cutBoundEq
#print axioms cutLenUpper
#print axioms falseLessLe
#print axioms appendDigitLen
#print axioms minAtUpper
#print axioms minAtLower
#print axioms cutStepLength
#print axioms subCutY
#print axioms subCutStep
#print axioms subCutBase
#print axioms cutZero
#print axioms cutEvenGuard
#print axioms cutOddGuard
#print axioms cutLenTransport
#print axioms cutRec
#print axioms cutInvSub
#print axioms cutInvBase
#print axioms cutInvHalf
#print axioms cutClosed
#print axioms cutCorrect
#print axioms paidBirthCarrier
#print axioms numericBirth
#print axioms planAtCongr
#print axioms numericGate
#print axioms numericMetadataBirth
#print axioms archivePaidBirth
#print axioms archiveNumericGate
#print axioms tinyNe
#print axioms tagSelect
#print axioms gateTagZero
#print axioms gateTagOne
#print axioms gateTagTwo
#print axioms gateTagThree
#print axioms numericOutput
#print axioms birthIndexPaid
#print axioms gateValueTag
#print axioms numericGateClause
#print axioms numericConstClause
#print axioms constShapeSat
#print axioms gateShapeSat
#print axioms anyForm_ctx
#print axioms generatedShapesSat
#print axioms initialFit_up
#print axioms extendAt_weaken
#print axioms generatedBaseAll
#print axioms archiveGeneratedBaseAll
#print axioms generatedReceiptRefutes
#print axioms archiveGeneratedReceipt

def exportCut : IO Unit := IO.FS.writeFile "/tmp/Z2187-cut-code.txt" (Z2155Builder.codeText cutCode)
#eval exportCut
end
end Z2187
