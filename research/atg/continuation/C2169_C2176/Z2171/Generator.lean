import BuilderBridge
namespace Z2171
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154 Z2155Builder Z2163
noncomputable section
set_option maxHeartbeats 10000000

def args5 {n:Nat} (q nc A pw plan:Term n):Sub 5 n :=
 Fin.cases q (Fin.cases nc (Fin.cases A (Fin.cases pw (fun _=>plan))))
def boundAt {n:Nat} (q nc A pw plan:Term n):Term n := .app extendBound (args5 q nc A pw plan)
def args6 {n:Nat} (r p nc A pw plan:Term n):Sub 6 n := Fin.cases r (args5 p nc A pw plan)
def stepAt {n:Nat} (r p nc A pw plan:Term n):Term n := .app extendStep (args6 r p nc A pw plan)
def baseAt {n:Nat} (nc A pw plan:Term n):Term n := .app (.compose (.var 1):Code 4) (Fin.cases nc (Fin.cases A (Fin.cases pw (fun _=>plan))))

theorem subExtend {n m:Nat} (f:Sub n m) (q nc A pw plan:Term n):
 substTerm f (extendAt q nc A pw plan)=extendAt (substTerm f q) (substTerm f nc) (substTerm f A) (substTerm f pw) (substTerm f plan) := by
 unfold extendAt; change Term.app extendCode _=Term.app extendCode _
 congr;funext i
 cases i using Fin.cases with
 | zero => rfl
 | succ i =>
   cases i using Fin.cases with
   | zero => rfl
   | succ i =>
     cases i using Fin.cases with
     | zero => rfl
     | succ i =>
       cases i using Fin.cases with
       | zero => rfl
       | succ i =>
         rfl

theorem subY {n:Nat} (q nc A pw plan:Term n) (g:Code 5) (t:Term 5):
 substTerm (args5 q nc A pw plan) (appY g t)=.app g (args5 (substTerm (args5 q nc A pw plan) t) nc A pw plan) := by
 unfold appY args5
 change Term.app g _=Term.app g _
 congr;funext i
 cases i using Fin.cases with
 | zero => rfl
 | succ i =>
   cases i using Fin.cases with
   | zero => rfl
   | succ i =>
     cases i using Fin.cases with
     | zero => rfl
     | succ i =>
       cases i using Fin.cases with
       | zero => rfl
       | succ i =>
         rfl

theorem subStep {n:Nat} (q nc A pw plan:Term n) (g:Code 6) (r p:Term 5):
 substTerm (args5 q nc A pw plan) (appStep g r p)=.app g (args6 (substTerm (args5 q nc A pw plan) r) (substTerm (args5 q nc A pw plan) p) nc A pw plan) := by
 unfold appStep args6 args5
 change Term.app g _=Term.app g _
 congr;funext i
 cases i using Fin.cases with
 | zero => rfl
 | succ i =>
   cases i using Fin.cases with
   | zero => rfl
   | succ i =>
     cases i using Fin.cases with
     | zero => rfl
     | succ i =>
       cases i using Fin.cases with
       | zero => rfl
       | succ i =>
         cases i using Fin.cases with
         | zero => rfl
         | succ i =>
           rfl

theorem subBase {n:Nat} (q nc A pw plan:Term n):
 substTerm (args5 q nc A pw plan) (appBase (.compose (.var 1):Code 4))=baseAt nc A pw plan := by
 unfold appBase baseAt args5
 change Term.app _ _=Term.app _ _
 rfl

theorem baseEq {n:Nat} (nc A pw plan:Term n): Derives [] (.eq (baseAt nc A pw plan) A) := by
 have h:=Derives.sub (Fin.cases nc (Fin.cases A (Fin.cases pw (fun _=>plan)))) (Derives.ax (Γ:=[]) (Ax.term (.var 1:Term 4)))
 simpa only [List.map_nil,subst,substTerm,vars,baseAt] using h

theorem boundEq {n:Nat} (q nc A pw plan:Term n): Derives [] (.eq (boundAt q nc A pw plan) (weight nc q)) := by
 have h:=Derives.sub (args5 q nc A pw plan) (Derives.ax (Γ:=[]) (Ax.term (mulT (smashT (.var 1:Term 5) C1) (smashT (.var 0) C1))))
 change Derives [] (.eq (.app extendBound (fun i=>args5 q nc A pw plan i)) _) at h
 simpa only [boundAt,weight,mulT,smashT,subst_binary,subst_const_one,substTerm] using h

theorem stepEq {n:Nat} (r p nc A pw plan:Term n): Derives [] (.eq (stepAt r p nc A pw plan) (builderStepR r p nc pw plan)) := by
 have h:=Derives.sub (args6 r p nc A pw plan) extendStep_exact
 rw [actual_builder_term_exact] at h
 have hs : substTerm (args6 r p nc A pw plan) (builderStepR (.var 0) (.var 1) (.var 2) (.var 4) (.var 5))=builderStepR r p nc pw plan := by
   simp only [builderStepR,gateValue,planAt,weight,addT,mulT,smashT,bitT,mspT,chooseT,eqT,xorT,negT,subst_slice_at,subst_binary,subst_unary,subst_const_zero,subst_const_one,subst_c2,subst_c3,subst_lenT,subst_succT,substTerm]
   rfl
 simpa only [List.map_nil,subst,hs,substTerm,vars,stepAt] using h

theorem zeroGuard {n:Nat} (nc A pw plan:Term n): Derives [] (.imp (.le A (weight nc C0)) (.eq (extendAt C0 nc A pw plan) A)) := by
 have h:=Derives.sub (args5 C0 nc A pw plan) extend_zero_guarded
 change Derives [] (.imp (.le (substTerm _ (appBase (.compose (.var 1):Code 4))) (substTerm _ (appY extendBound z))) (.eq (substTerm _ (appY extendCode z)) (substTerm _ (appBase (.compose (.var 1):Code 4))))) at h
 simp only [subBase,subY,subst_zero_hist] at h
 change Derives [] (.imp (.le (baseAt nc A pw plan) (boundAt C0 nc A pw plan)) (.eq (extendAt C0 nc A pw plan) (baseAt nc A pw plan))) at h
 apply Derives.impI
 have hh:Derives [.le A (weight nc C0)] (.le A (weight nc C0)):=Derives.hyp (by simp)
 have ha:=weak0 (Γ:=[.le A (weight nc C0)]) (baseEq nc A pw plan)
 have hb:=weak0 (Γ:=[.le A (weight nc C0)]) (boundEq C0 nc A pw plan)
 exact eq_trans_obj (Derives.impE (weak0 h) (replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object ha) hh))) ha

theorem evenGuard {n:Nat} (p nc A pw plan:Term n):
 Derives [] (.imp (.and (.not (.eq p C0)) (.le (builderStepR (extendAt p nc A pw plan) p nc pw plan) (weight nc (mulT C2 p))))
 (.eq (extendAt (mulT C2 p) nc A pw plan) (builderStepR (extendAt p nc A pw plan) p nc pw plan))) := by
 have h:=Derives.sub (args5 p nc A pw plan) extend_even_guarded
 change Derives [] (.imp (.and (.not (.eq (substTerm _ (.var 0)) (substTerm _ z))) (.le (substTerm _ (appStep extendStep (appY extendCode (.var 0)) (.var 0))) (substTerm _ (appY extendBound (mul two (.var 0)))))) (.eq (substTerm _ (appY extendCode (mul two (.var 0)))) (substTerm _ (appStep extendStep (appY extendCode (.var 0)) (.var 0))))) at h
 simp only [subStep,subY,subst_zero_hist,subst_mul_hist,subst_two_hist,substTerm] at h
 rw [←mulT_eq] at h
 change Derives [] (.imp (.and (.not (.eq p C0)) (.le (stepAt (extendAt p nc A pw plan) p nc A pw plan) (boundAt (mulT C2 p) nc A pw plan))) (.eq (extendAt (mulT C2 p) nc A pw plan) (stepAt (extendAt p nc A pw plan) p nc A pw plan))) at h
 apply Derives.impI
 let H:Form n:=.and (.not (.eq p C0)) (.le (builderStepR (extendAt p nc A pw plan) p nc pw plan) (weight nc (mulT C2 p)))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hs:=weak0 (Γ:=[H]) (stepEq (extendAt p nc A pw plan) p nc A pw plan)
 have hb:=weak0 (Γ:=[H]) (boundEq (mulT C2 p) nc A pw plan)
 exact eq_trans_obj (Derives.impE (weak0 h) (Derives.andI (Derives.andL hh) (replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object hs) (Derives.andR hh))))) hs

theorem oddGuard {n:Nat} (p nc A pw plan:Term n):
 Derives [] (.imp (.le (builderStepR (extendAt p nc A pw plan) p nc pw plan) (weight nc (succT (mulT C2 p))))
 (.eq (extendAt (succT (mulT C2 p)) nc A pw plan) (builderStepR (extendAt p nc A pw plan) p nc pw plan))) := by
 have h:=Derives.sub (args5 p nc A pw plan) extend_odd_guarded
 change Derives [] (.imp (.le (substTerm _ (appStep extendStep (appY extendCode (.var 0)) (.var 0))) (substTerm _ (appY extendBound (succ (mul two (.var 0)))))) (.eq (substTerm _ (appY extendCode (succ (mul two (.var 0))))) (substTerm _ (appStep extendStep (appY extendCode (.var 0)) (.var 0))))) at h
 have hsucc (t:Term 5):substTerm (args5 p nc A pw plan) (succ t)=succ (substTerm (args5 p nc A pw plan) t) := rfl
 simp only [subStep,subY,hsucc,subst_mul_hist,subst_two_hist,substTerm] at h
 rw [←mulT_eq] at h
 change Derives [] (.imp (.le (stepAt (extendAt p nc A pw plan) p nc A pw plan) (boundAt (succT (mulT C2 p)) nc A pw plan)) (.eq (extendAt (succT (mulT C2 p)) nc A pw plan) (stepAt (extendAt p nc A pw plan) p nc A pw plan))) at h
 apply Derives.impI
 let H:Form n:=.le (builderStepR (extendAt p nc A pw plan) p nc pw plan) (weight nc (succT (mulT C2 p)))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hs:=weak0 (Γ:=[H]) (stepEq (extendAt p nc A pw plan) p nc A pw plan)
 have hb:=weak0 (Γ:=[H]) (boundEq (succT (mulT C2 p)) nc A pw plan)
 exact eq_trans_obj (Derives.impE (weak0 h) (replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object hs) hh))) hs

theorem extendCongr {n:Nat} {Γ:List (Form n)} (q t nc A pw plan:Term n) (h:Derives Γ (.eq q t)):
 Derives Γ (.eq (extendAt q nc A pw plan) (extendAt t nc A pw plan)) := by
 let P:Form (n+1):=.eq (weaken (extendAt q nc A pw plan)) (extendAt (.var 0) (weaken nc) (weaken A) (weaken pw) (weaken plan))
 have hp (u:Term n):instanceOf P u=.eq (extendAt q nc A pw plan) (extendAt u nc A pw plan) := by
   simp only [P,instanceOf,subst,subst_weaken_term,subExtend,substTerm,plug]
   rfl
 rw [←hp t]
 apply Derives.eqReplace P q t h
 rw [hp q];exact Derives.eqRefl _

theorem actualRec {n:Nat} (q nc A pw plan:Term n):
 Derives [] (.imp (.and (.not (.eq q C0)) (.eq (mspT (extendAt (mspT q C1) nc A pw plan) (pos nc (mspT q C1))) C0))
  (.and (.eq (extendAt q nc A pw plan) (builderStepR (extendAt (mspT q C1) nc A pw plan) (mspT q C1) nc pw plan))
    (.eq (mspT (extendAt q nc A pw plan) (pos nc q)) C0))) := by
 apply Derives.impI
 let p:=mspT q C1
 let r:=extendAt p nc A pw plan
 let H:Form n:=.and (.not (.eq q C0)) (.eq (mspT r (pos nc p)) C0)
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hf:=Derives.impE (weak0 (builder_step_fit r p q nc pw plan))
   (Derives.andI (Derives.andR hh) (Derives.andI (Derives.andL hh) (Derives.eqRefl _)))
 have hp:Derives [] (.or (.eq q (mulT C2 p)) (.eq q (succT (mulT C2 p)))) := by
   simpa only [msT_eq,mulT_eq,p] using parity_obj q
 have hEq:Derives [H] (.eq (extendAt q nc A pw plan) (builderStepR r p nc pw plan)) := by
   apply Derives.orE (weak0 hp)
   · let e:=mulT C2 p
     let Δ:List (Form n):=[.eq q e,H]
     have he:Derives Δ (.eq q e):=Derives.hyp (by simp [Δ])
     have hn:Derives Δ (.not (.eq p C0)) := by
       apply Derives.notI
       have hz:Derives (.eq p C0::Δ) (.eq p C0):=Derives.hyp (by simp)
       have hm:=binary_congr_right .mul C2 p C0 hz
       exact Derives.notE (wcons _ (wcons _ (Derives.andL hh))) (eq_trans_obj (wcons _ he) (eq_trans_obj hm (weak0 (mul_zero_obj C2))))
     have hw:=binary_congr_right .mul (smashT nc C1) _ _ (binary_congr_left .smash _ _ C1 he)
     have hc:=replace_le_right hw (wcons _ (Derives.andL hf))
     exact eq_trans_obj (extendCongr q e nc A pw plan he) (Derives.impE (weak0 (evenGuard p nc A pw plan)) (Derives.andI hn hc))
   · let e:=succT (mulT C2 p)
     let Δ:List (Form n):=[.eq q e,H]
     have he:Derives Δ (.eq q e):=Derives.hyp (by simp [Δ])
     have hw:=binary_congr_right .mul (smashT nc C1) _ _ (binary_congr_left .smash _ _ C1 he)
     have hc:=replace_le_right hw (wcons _ (Derives.andL hf))
     exact eq_trans_obj (extendCongr q e nc A pw plan he) (Derives.impE (weak0 (oddGuard p nc A pw plan)) hc)
 exact Derives.andI hEq (eq_trans_obj (binary_congr_left .msp _ _ _ hEq) (Derives.andR hf))

def initialFit {n:Nat} (nc A:Term n):Form n:=.eq (mspT A (lenT nc)) C0
def fitAt {n:Nat} (q nc A pw plan:Term n):Form n:=.eq (mspT (extendAt q nc A pw plan) (pos nc q)) C0
def fitInv {n:Nat} (q nc A pw plan:Term n):Form n:=.imp (initialFit nc A) (fitAt q nc A pw plan)
def fitOpen : OpenFormula 5:=.imp (.eq (mspT (.var 2) (lenT (.var 1))) C0)
 (.eq (mspT (extendAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (pos (.var 1) (.var 0))) C0)

theorem subFit {n m:Nat} (s:Sub n m) (q nc A pw plan:Term n):
 subst s (fitInv q nc A pw plan)=fitInv (substTerm s q) (substTerm s nc) (substTerm s A) (substTerm s pw) (substTerm s plan) := by
 simp only [fitInv,initialFit,fitAt,pos,subst,mspT,addT,subst_binary,subst_const_zero,subExtend,subst_lenT]

theorem initialPos {n:Nat} (nc:Term n):Derives [] (.eq (pos nc C0) (lenT nc)) :=
 eq_trans_obj (binary_congr_right .add (lenT nc) _ _ len_zero_obj) (add_zero_obj _)

theorem initialWeight {n:Nat} (nc:Term n):Derives [] (.eq (weight nc C0) (smashT nc C1)) :=
 eq_trans_obj (binary_congr_right .mul (smashT nc C1) _ _ smashZero) (mulOneRight _)

theorem fitBaseEq {n:Nat} (nc A pw plan:Term n):Derives [] (.imp (initialFit nc A) (.eq (extendAt C0 nc A pw plan) A)) := by
 apply Derives.impI
 have h:Derives [initialFit nc A] (initialFit nc A):=Derives.hyp (by simp)
 have hl:=zero_tail_len_bound A (lenT nc) h
 have hs:=Derives.andL (Derives.impE (weak0 (length_fit_smash nc A)) hl)
 exact Derives.impE (weak0 (zeroGuard nc A pw plan)) (replace_le_right (eq_symm_object (weak0 (initialWeight nc))) hs)

theorem fitBase {n:Nat} (nc A pw plan:Term n):Derives [] (fitInv C0 nc A pw plan) := by
 apply Derives.impI
 have h:Derives [initialFit nc A] (initialFit nc A):=Derives.hyp (by simp)
 have he:=Derives.impE (weak0 (fitBaseEq nc A pw plan)) h
 exact eq_trans_obj (binary_congr_left .msp _ _ _ he)
   (eq_trans_obj (binary_congr_right .msp A _ _ (weak0 (initialPos nc))) h)

theorem fitHalf {n:Nat} (q nc A pw plan:Term n):Derives [] (.imp (fitInv (mspT q C1) nc A pw plan) (fitInv q nc A pw plan)) := by
 apply Derives.impI;apply Derives.impI
 let H:=initialFit nc A
 let I:=fitInv (mspT q C1) nc A pw plan
 let Γ:List (Form n):=[H,I]
 have h:Derives Γ H:=Derives.hyp (by simp [Γ])
 have ih:Derives Γ I:=Derives.hyp (by simp [Γ])
 apply Derives.orE (weak0 (em_obj (.eq q C0)))
 · have hz:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
   have he:=extendCongr q C0 nc A pw plan hz
   have hp:=binary_congr_right .add (lenT nc) _ _ (unary_congr_obj .len _ _ hz)
   have hb:=Derives.impE (weak0 (fitBase nc A pw plan)) (wcons (.eq q C0) h)
   exact eq_trans_obj (binary_congr_left .msp _ _ _ he)
      (eq_trans_obj (binary_congr_right .msp _ _ _ hp) hb)
 · have hn:Derives (.not (.eq q C0)::Γ) (.not (.eq q C0)):=Derives.hyp (by simp)
   have hf:=Derives.impE (wcons (.not (.eq q C0)) ih) (wcons (.not (.eq q C0)) h)
   exact Derives.andR (Derives.impE (weak0 (actualRec q nc A pw plan)) (Derives.andI hn hf))

theorem fitClosed:Derives [] (.all (embedOpen fitOpen)) := by
 have hE:embedOpen fitOpen=fitInv (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction fitOpen)) ?_) ?_
 · unfold pindBase instanceOf;rw [hE,subFit];exact fitBase (.var 0:Term 4) (.var 1) (.var 2) (.var 3)
 · apply Derives.allI
   unfold pindParent;rw [hE,subFit];simpa only [substTerm,msT_eq] using fitHalf (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)

theorem generatorFit {n:Nat} (q nc A pw plan:Term n):Derives [] (fitInv q nc A pw plan) := by
 have h:=reopen_first _ fitClosed
 change Derives [] (fitInv (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)) at h
 have hs:=Derives.sub (args5 q nc A pw plan) h
 rw [List.map_nil,subFit] at hs
 exact hs

theorem generatorStep {n:Nat} (q nc A pw plan:Term n):Derives [] (.imp (.and (initialFit nc A) (.not (.eq q C0)))
 (.eq (extendAt q nc A pw plan) (builderStepR (extendAt (mspT q C1) nc A pw plan) (mspT q C1) nc pw plan))) := by
 apply Derives.impI
 let H:Form n:=.and (initialFit nc A) (.not (.eq q C0))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hf:=Derives.impE (weak0 (generatorFit (mspT q C1) nc A pw plan)) (Derives.andL hh)
 exact Derives.andL (Derives.impE (weak0 (actualRec q nc A pw plan)) (Derives.andI (Derives.andR hh) hf))

theorem generatorOld {n:Nat} (q nc A pw plan i:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.and (.not (.eq q C0)) (strictF i (pos nc (mspT q C1)))))
  (.eq (bitT (extendAt q nc A pw plan) i) (bitT (extendAt (mspT q C1) nc A pw plan) i))) := by
 apply Derives.impI
 let p:=mspT q C1
 let r:=extendAt p nc A pw plan
 let H:Form n:=.and (initialFit nc A) (.and (.not (.eq q C0)) (strictF i (pos nc p)))
 have h:Derives [H] H:=Derives.hyp (by simp)
 have he:=Derives.impE (weak0 (generatorStep q nc A pw plan)) (Derives.andI (Derives.andL h) (Derives.andL (Derives.andR h)))
 exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i he))
  (Derives.impE (weak0 (builder_step_old_bit r p nc pw plan i)) (Derives.andR (Derives.andR h)))

theorem generatorNew {n:Nat} (q nc A pw plan:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.not (.eq q C0)))
  (.eq (bitT (extendAt q nc A pw plan) (pos nc (mspT q C1)))
    (gateValue pw plan (lenT (mspT q C1)) (extendAt (mspT q C1) nc A pw plan)))) := by
 apply Derives.impI
 let p:=mspT q C1
 let r:=extendAt p nc A pw plan
 let H:Form n:=.and (initialFit nc A) (.not (.eq q C0))
 have h:Derives [H] H:=Derives.hyp (by simp)
 have he:=Derives.impE (weak0 (generatorStep q nc A pw plan)) h
 have hf:=Derives.impE (weak0 (generatorFit p nc A pw plan)) (Derives.andL h)
 exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ (pos nc p) he))
    (Derives.impE (weak0 (builder_step_new_bit r p nc pw plan)) hf)

theorem generatorSiblings {n:Nat} (p nc A pw plan:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.not (.eq p C0)))
 (.eq (extendAt (mulT C2 p) nc A pw plan) (extendAt (succT (mulT C2 p)) nc A pw plan))) := by
 apply Derives.impI
 let e:=mulT C2 p
 let o:=succT e
 let r:=extendAt p nc A pw plan
 let H:Form n:=.and (initialFit nc A) (.not (.eq p C0))
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hp:=Derives.impE (weak0 (generatorFit p nc A pw plan)) (Derives.andL h)
 have he:Derives [H] (.not (.eq e C0)) := by
   apply Derives.notI
   have hz:Derives (.eq e C0::[H]) (.eq e C0):=Derives.hyp (by simp)
   exact Derives.notE (wcons _ (Derives.andR h)) (Derives.impE (weak0 (twoCancel_at p)) hz)
 have ho:Derives [H] (.not (.eq o C0)):=weak0 (succ_ne_zero_obj e)
 have hpe:Derives [H] (.eq (mspT e C1) p):=digit_half_at false e p (Derives.eqRefl _)
 have hpo:Derives [H] (.eq (mspT o C1) p):=digit_half_at true o p (Derives.eqRefl _)
 have hce:=Derives.andL (Derives.impE (weak0 (builder_step_fit r p e nc pw plan)) (Derives.andI hp (Derives.andI he hpe)))
 have hco:=Derives.andL (Derives.impE (weak0 (builder_step_fit r p o nc pw plan)) (Derives.andI hp (Derives.andI ho hpo)))
 have h1:=Derives.impE (weak0 (evenGuard p nc A pw plan)) (Derives.andI (Derives.andR h) hce)
 have h2:=Derives.impE (weak0 (oddGuard p nc A pw plan)) hco
 exact eq_trans_obj h1 (eq_symm_object h2)

theorem archivedGeneratorFit (q nc A pw plan:Term 5):Archived.PrintedProvable (Archived.closeAll (fitInv q nc A pw plan)) :=
 exact_archived_transfer _ (generatorFit q nc A pw plan)
theorem archivedGeneratorOld (q nc A pw plan i:Term 6):Archived.PrintedProvable (Archived.closeAll (.imp (.and (initialFit nc A) (.and (.not (.eq q C0)) (strictF i (pos nc (mspT q C1)))))
  (.eq (bitT (extendAt q nc A pw plan) i) (bitT (extendAt (mspT q C1) nc A pw plan) i)))) :=
 exact_archived_transfer _ (generatorOld q nc A pw plan i)
theorem archivedGeneratorNew (q nc A pw plan:Term 5):Archived.PrintedProvable (Archived.closeAll (.imp (.and (initialFit nc A) (.not (.eq q C0)))
  (.eq (bitT (extendAt q nc A pw plan) (pos nc (mspT q C1)))
    (gateValue pw plan (lenT (mspT q C1)) (extendAt (mspT q C1) nc A pw plan))))) :=
 exact_archived_transfer _ (generatorNew q nc A pw plan)

#print axioms subExtend
#print axioms subY
#print axioms subStep
#print axioms subBase
#print axioms baseEq
#print axioms boundEq
#print axioms stepEq
#print axioms zeroGuard
#print axioms evenGuard
#print axioms oddGuard
#print axioms extendCongr
#print axioms actualRec
#print axioms subFit
#print axioms initialPos
#print axioms initialWeight
#print axioms fitBaseEq
#print axioms fitBase
#print axioms fitHalf
#print axioms fitClosed
#print axioms generatorFit
#print axioms generatorStep
#print axioms generatorOld
#print axioms generatorNew
#print axioms generatorSiblings
#print axioms archivedGeneratorFit
#print axioms archivedGeneratorOld
#print axioms archivedGeneratorNew
end
end Z2171
