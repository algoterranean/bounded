namespace R2169
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154
noncomputable section
set_option maxHeartbeats 6000000
abbrev OC := ATG.BinaryPVSelect.chooseCode
abbrev oldNot := ATG.BinaryPVNamedPower.notCode
abbrev oldBit := ATG.BinaryPVGrammarBits.bitCode
abbrev oldStep := ATG.BinaryPVIteration.stepCode ATG.BinaryPVCompare.leStep
abbrev oldLoop := ATG.BinaryPVCompare.leLoop
abbrev oldLe := ATG.BinaryPVCompare.leCode

def chooseOld {n:Nat} (s a b:Term n):Term n:=ternary OC s a b
def chooseBound {n:Nat} (s a b:Term n):Term n:=ternary (.compose (add (.var 1) (.var 2))) s a b
theorem chooseBound_eq {n:Nat}(s a b:Term n):Derives [] (.eq (chooseBound s a b) (addT a b)):=by
  let t : Term 3 := add (.var 1) (.var 2)
  let σ : Sub 3 n := Fin.cases s (Fin.cases a (fun _=>b))
  have h:=Derives.sub σ (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have ht : substTerm σ t=addT a b:=by
    unfold t
    rw [←addT_eq]
    simp only [addT,subst_binary,substTerm]
    rfl
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,ht,chooseBound,ternary] using h

theorem old_choose_zero {n:Nat}(a b:Term n):Derives [] (.eq (chooseOld C0 a b) b):=by
  let g : Code 2 := .compose (.var 1)
  let h : Code 4 := .compose (.var 2)
  let B : Code 3 := .compose (add (.var 1) (.var 2))
  have hz : Derives [] (embedOpen (.imp (.le (appBase g) (appY B z))
      (.eq (appY OC z) (appBase g)))) := by
    apply Derives.ax
    exact Ax.notation g h h B _ (by simp [notationAxioms,OC,ATG.BinaryPVSelect.chooseCode,g,h,B,yVar])
  let σ : Sub 3 n := Fin.cases C0 (Fin.cases a (fun _=>b))
  have hs:=Derives.sub σ hz
  have hg : substTerm σ (appBase g)=binary g a b :=rfl
  have hh:Derives [] (.imp (.le (binary g a b) (chooseBound C0 a b)) (.eq (chooseOld C0 a b) (binary g a b))) := by
    simpa only [List.map_nil,embedOpen,subst,subst_zero_hist,wit_args_Y,hg,chooseBound,chooseOld,ternary,σ,substTerm,B] using hs
  have he:Derives [] (.eq (binary g a b) b):=by
    let t : Term 2:=.var 1
    have hi := Derives.sub (Fin.cases a (fun _=>b)) (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,binary,g,t] using hi
  have hb:=replace_le_right (eq_symm_object (chooseBound_eq C0 a b))
    (replace_le_left (eq_symm_object he) (Derives.andR (addBounds_source a b)))
  exact eq_trans_obj (Derives.impE hh hb) he

theorem old_choose_one {n:Nat}(a b:Term n):Derives [] (.eq (chooseOld C1 a b) a):=by
  let g : Code 2 := .compose (.var 1)
  let h : Code 4 := .compose (.var 2)
  let B : Code 3 := .compose (add (.var 1) (.var 2))
  have ha : Derives [] (embedOpen (.imp
    (.le (appStep h (appY OC (.var 0)) (.var 0)) (appY B (succ (mul two (.var 0)))))
    (.eq (appY OC (succ (mul two (.var 0)))) (appStep h (appY OC (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation g h h B _ (by simp [notationAxioms,OC,ATG.BinaryPVSelect.chooseCode,g,h,B,yVar])
  let s:Sub 3 n:=Fin.cases C0 (Fin.cases a (fun _=>b))
  have hs:=Derives.sub s ha
  have hg(t u:Term 3):substTerm s (appStep h t u)=quaternary h (substTerm s t) (substTerm s u) a b :=by
    unfold appStep quaternary
    change Term.app h _ = Term.app h _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases <;>rfl
  have hsucc(t:Term 3):substTerm s (succ t)=succT (substTerm s t):=rfl
  let v:=succT (mulT C2 (C0:Term n))
  let r:=quaternary h (chooseOld C0 a b) C0 a b
  have hh:Derives [] (.imp (.le r (chooseBound v a b)) (.eq (chooseOld v a b) r)) := by
    simpa only [List.map_nil,embedOpen,subst,wit_args_Y,hg,hsucc,subst_mul_hist,subst_two_hist,substTerm,chooseOld,chooseBound,ternary,s,r,v,B,mulT_eq] using hs
  have he:Derives [] (.eq r a):=by
    let t : Term 4:=.var 2
    let σ:Sub 4 n:=Fin.cases (chooseOld C0 a b) (Fin.cases C0 (Fin.cases a (fun _=>b)))
    have hi:=Derives.sub σ (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,σ,r,h,t,quaternary] using hi
  have hb:=replace_le_right (eq_symm_object (chooseBound_eq v a b))
    (replace_le_left (eq_symm_object he) (Derives.andL (addBounds_source a b)))
  have hval:=eq_trans_obj (Derives.impE hh hb) he
  have hv : Derives [] (.eq v C1):=unary_congr_obj .succ _ _ (mul_zero_obj C2)
  have hcong : Derives [] (.eq (chooseOld v a b) (chooseOld C1 a b)):=by
    let p : Form (n+1):=.eq (weaken (chooseOld v a b)) (chooseOld (.var 0) (weaken a) (weaken b))
    have ht(t:Term n):instanceOf p t=.eq (chooseOld v a b) (chooseOld t a b):=by
      unfold p instanceOf subst
      rw [subst_weaken_term]
      simp only [chooseOld,subst_ternary,subst_weaken_term,substTerm]
      rfl
    rw [←ht C1]
    apply Derives.eqReplace p v C1 hv
    rw [ht v]; exact Derives.eqRefl _
  exact eq_trans_obj (eq_symm_object hcong) hval

theorem old_choose_bool {n:Nat}{Γ:List (Form n)}(s a b:Term n)(u:Bool)
    (hs:Derives Γ (.eq s (cv u))):Derives Γ (.eq (chooseOld s a b) (if u then a else b)):=by
  let p:Form (n+1):=.eq (weaken (chooseOld s a b)) (chooseOld (.var 0) (weaken a) (weaken b))
  have ht(t:Term n):instanceOf p t=.eq (chooseOld s a b) (chooseOld t a b):=by
    unfold p instanceOf subst
    rw [subst_weaken_term]
    simp only [chooseOld,subst_ternary,subst_weaken_term,substTerm]
    rfl
  have hc:Derives Γ (.eq (chooseOld s a b) (chooseOld (cv u) a b)):=by
    rw [←ht (cv u)]; apply Derives.eqReplace p s (cv u) hs
    rw [ht s]; exact Derives.eqRefl _
  cases u
  · exact eq_trans_obj hc (weak0 (old_choose_zero a b))
  · exact eq_trans_obj hc (weak0 (old_choose_one a b))
-- Literal old bit0 and zero tests coincide with G2036 syntax.
theorem old_not_identity : oldNot=zcheckCode:=rfl
theorem old_lsb_identity : ATG.BinaryPVGrammarBits.lsbCode=bit0Code:=rfl
theorem old_bit_expand {n:Nat}(a i:Term n):Derives [] (.eq (binary oldBit a i) (bitT a i)):=by
  let t : Term 2:=.app ATG.BinaryPVGrammarBits.lsbCode (fun _=>ms (.var 0) (.var 1))
  let s:Sub 2 n:=Fin.cases a (fun _=>i)
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=bitT a i:=by
    unfold t bitT
    rw [old_lsb_identity,←msT_eq]
    simp only [subst_unary,subst_binary,substTerm,mspT,s]
    rfl
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,binary,t,oldBit,ATG.BinaryPVGrammarBits.bitCode] using ht

theorem old_not_ground {n:Nat}(u:Bool):Derives [] (.eq (unary oldNot (cv u:Term n)) (cv (!u))):=by
  rw [old_not_identity]
  cases u
  · have h:=Derives.sub (fun _ => (C0:Term n)) zero_zero_obj
    simpa only [List.map_nil,subst,subst_zero_hist,wit_args_Y,appY_unary,subst_unary,subst_const_zero,subst_const_one,cv] using h
  · have h:=Derives.sub (fun _=>(C0:Term n)) zero_odd_obj
    have hs:substTerm (fun _ : Fin 1=>(C0:Term n)) (succ (mul two (.var 0)))=succT (mulT C2 C0):=by
      change succT (substTerm (fun _ : Fin 1=>(C0:Term n)) (mul two (.var 0)))=_
      simp only [subst_mul_hist,subst_two_hist,substTerm,mulT_eq]
      rfl
    have hh:Derives [] (.eq (unary zcheckCode (succT (mulT C2 (C0:Term n)))) C0):=by
      simpa only [List.map_nil,subst,wit_args_Y,subst_mul_hist,subst_two_hist,substTerm,mulT_eq,appY_unary,subst_unary,subst_const_zero,subst_succT,hs] using h
    exact eq_trans_obj (eq_symm_object (unary_congr_obj zcheckCode _ _ (unary_congr_obj .succ _ _ (mul_zero_obj C2)))) hh

def oldEqBit {n:Nat}(a b:Term n):Term n:=addT (mulT a b) (mulT (unary oldNot a) (unary oldNot b))
theorem old_eqbit_branch {n:Nat}{Γ:List (Form n)}(a b:Term n)(u v:Bool)
    (ha:Derives Γ (.eq a (cv u)))(hb:Derives Γ (.eq b (cv v))):
    Derives Γ (.eq (oldEqBit a b) (cv (u==v))) :=by
  have h1:=eq_trans_obj (binary_congr_left .mul a _ b ha) (eq_trans_obj
    (binary_congr_right .mul (cv u) b _ hb) (weak0 (ground_mul_bits u v)))
  have hna:=eq_trans_obj (unary_congr_obj oldNot _ _ ha) (weak0 (old_not_ground u))
  have hnb:=eq_trans_obj (unary_congr_obj oldNot _ _ hb) (weak0 (old_not_ground v))
  have h2:=eq_trans_obj (binary_congr_left .mul _ _ _ hna) (eq_trans_obj
    (binary_congr_right .mul (cv (!u)) _ _ hnb) (weak0 (ground_mul_bits (!u) (!v))))
  have he:=eq_trans_obj (binary_congr_left .add _ _ _ h1) (binary_congr_right .add _ _ _ h2)
  cases u <;> cases v
  · exact eq_trans_obj he (weak0 (zero_add_bit true))
  · exact eq_trans_obj he (weak0 (add_zero_obj C0))
  · exact eq_trans_obj he (weak0 (add_zero_obj C0))
  · exact eq_trans_obj he (weak0 (add_zero_obj C1))

theorem oldStep_formula {n:Nat}(r p a b:Term n):
    Derives [] (.eq (quaternary oldStep r p a b)
      (chooseOld (oldEqBit (binary oldBit a (lenT p)) (binary oldBit b (lenT p))) r
        (unary oldNot (binary oldBit a (lenT p))))) :=by
  let t : Term 4 := .app ATG.BinaryPVCompare.leStep (Fin.cases (.var 0)
    (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ)))
  let s:Sub 4 n:=Fin.cases r (Fin.cases p (Fin.cases a (fun _=>b)))
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he : substTerm s t=quaternary ATG.BinaryPVCompare.leStep r (lenT p) a b:=by
    unfold t quaternary
    change Term.app ATG.BinaryPVCompare.leStep _ = Term.app ATG.BinaryPVCompare.leStep _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases <;>rfl
  have h1:Derives [] (.eq (quaternary oldStep r p a b) (quaternary ATG.BinaryPVCompare.leStep r (lenT p) a b)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,quaternary,oldStep,ATG.BinaryPVIteration.stepCode,t,s] using ht
  let t2 : Term 4:=ATG.BinaryPVSelect.chooseT (ATG.BinaryPVSelect.eqBitT ATG.BinaryPVCompare.ac ATG.BinaryPVCompare.bc) (.var 0) (ATG.BinaryPVNamedPower.notT ATG.BinaryPVCompare.ac)
  let s2:Sub 4 n:=Fin.cases r (Fin.cases (lenT p) (Fin.cases a (fun _=>b)))
  have ht2:=Derives.sub s2 (Derives.ax (Ax.term t2):Derives [] (embedOpen (termAxiom t2)))
  have hform:Derives [] (.eq (quaternary ATG.BinaryPVCompare.leStep r (lenT p) a b) (substTerm s2 t2)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,quaternary,ATG.BinaryPVCompare.leStep,t2,s2] using ht2
  have hterm:substTerm s2 t2=chooseOld (oldEqBit (binary oldBit a (lenT p)) (binary oldBit b (lenT p))) r (unary oldNot (binary oldBit a (lenT p))):=by
    have hc {m:Nat}(x y w:Term m):ATG.BinaryPVSelect.chooseT x y w=chooseOld x y w:=by
      unfold ATG.BinaryPVSelect.chooseT chooseOld ternary
      congr; funext j; cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>have hj:j=0:=Subsingleton.elim j 0;subst j;rfl
    have hb {m:Nat}(x y:Term m):ATG.BinaryPVCompare.bitT x y=binary oldBit x y:=by
      unfold ATG.BinaryPVCompare.bitT binary
      congr; funext j; cases j using Fin.cases with
      | zero=>rfl
      | succ j=>have hj:j=0:=Subsingleton.elim j 0;subst j;rfl
    unfold t2
    rw [hc]
    unfold ATG.BinaryPVSelect.eqBitT ATG.BinaryPVCompare.ac ATG.BinaryPVCompare.bc ATG.BinaryPVNamedPower.notT
    rw [←addT_eq,←mulT_eq,←mulT_eq,hb,hb]
    unfold chooseOld oldEqBit
    change substTerm s2 (ternary OC
      (addT (mulT (binary oldBit (.var 2) (.var 1)) (binary oldBit (.var 3) (.var 1)))
      (mulT (unary oldNot (binary oldBit (.var 2) (.var 1))) (unary oldNot (binary oldBit (.var 3) (.var 1)))))
      (.var 0) (unary oldNot (binary oldBit (.var 2) (.var 1))))=_
    simp only [subst_ternary,subst_binary,subst_unary,substTerm,s2,addT,mulT]
    rfl
  rw [hterm] at hform
  exact eq_trans_obj h1 hform

theorem oldStep_digit_result {n:Nat}{Γ:List (Form n)}(u v:Bool)(r p a b:Term n)
    (ha:Derives Γ (.eq (bitT a (lenT p)) (cv u)))(hb:Derives Γ (.eq (bitT b (lenT p)) (cv v))):
    Derives Γ (.eq (quaternary oldStep r p a b) (nextDigit u v r)):=by
  let x:=binary oldBit a (lenT p);let y:=binary oldBit b (lenT p)
  have hx:Derives Γ (.eq x (cv u)):=eq_trans_obj (weak0 (old_bit_expand a (lenT p))) ha
  have hy:Derives Γ (.eq y (cv v)):=eq_trans_obj (weak0 (old_bit_expand b (lenT p))) hb
  have hs:=old_eqbit_branch x y u v hx hy
  have hc:=old_choose_bool (oldEqBit x y) r (unary oldNot x) (u==v) hs
  have hn:=eq_trans_obj (unary_congr_obj oldNot _ _ hx) (weak0 (old_not_ground u))
  have hf:=eq_trans_obj (weak0 (oldStep_formula r p a b)) hc
  cases u <;> cases v
  · exact hf
  · exact eq_trans_obj hf hn
  · exact eq_trans_obj hf hn
  · exact hf
theorem oldLoop_scanC : oldLoop=scanC oldStep:=rfl

theorem oldStep_guard : Derives [] (.imp (.le (.var 0) C1) (.le (.app oldStep (vars 4)) C1)):=by
  let r : Term 4:=.var 0
  let p : Term 4:=.var 1
  let a : Term 4:=.var 2
  let b : Term 4:=.var 3
  have he : (.app oldStep (vars 4))=quaternary oldStep r p a b:=by
    unfold vars quaternary r p a b
    congr; funext j
    have hj:j=0∨j=1∨j=2∨j=3:=by omega
    rcases hj with h|h|h|h <;> subst j <;>rfl
  rw [he]
  apply Derives.impI
  let Γ : List (Form 4):=[.le r C1]
  have hr : Derives Γ (.le r C1):=Derives.hyp (by simp [Γ])
  have ha : Derives Γ (boolForm (bitT a (lenT p))):=weak0 (bit_boolean _)
  have hb : Derives Γ (boolForm (bitT b (lenT p))):=weak0 (bit_boolean _)
  apply Derives.orE ha
  · apply Derives.orE (wcons _ hb)
    · exact replace_le_left (eq_symm_object (oldStep_digit_result false false r p a b
       (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))) (wcons _ (wcons _ hr))
    · exact replace_le_left (eq_symm_object (oldStep_digit_result false true r p a b
       (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))) (weak0 (one_le_one_any _))
  · apply Derives.orE (wcons _ hb)
    · exact replace_le_left (eq_symm_object (oldStep_digit_result true false r p a b
       (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))) (weak0 (zero_le_term _))
    · exact replace_le_left (eq_symm_object (oldStep_digit_result true true r p a b
       (Derives.hyp (by simp [cv])) (Derives.hyp (by simp [cv])))) (wcons _ (wcons _ hr))

def beforeLex {n : Nat} (p a b r : Term n) : Form n :=
  lexF (mspT a (lenT p)) (mspT b (lenT p)) r
def afterLex {n : Nat} (p a b r : Term n) : Form n :=
  lexF (mspT a (succT (lenT p))) (mspT b (succT (lenT p))) (quaternary oldStep r p a b)

theorem lexStep_branch {n : Nat} {Γ : List (Form n)} (u v : Bool) (p a b r : Term n)
    (ha : Derives Γ (.eq (mspT a (lenT p)) (digitT u (mspT a (succT (lenT p))))))
    (hb : Derives Γ (.eq (mspT b (lenT p)) (digitT v (mspT b (succT (lenT p))))))
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.and (.imp (beforeLex p a b r) (afterLex p a b r))
      (.imp (afterLex p a b r) (beforeLex p a b r))) := by
  let a' := mspT a (succT (lenT p)); let b' := mspT b (succT (lenT p))
  have hbitA := bit_digit_source u a (lenT p) a' ha
  have hbitB := bit_digit_source v b (lenT p) b' hb
  have hh := oldStep_digit_result u v r p a b hbitA hbitB
  apply Derives.andI
  · apply Derives.impI
    have h : Derives (beforeLex p a b r::Γ) (beforeLex p a b r) := Derives.hyp (by simp)
    have h1 := lex_transport _ _ r _ _ r (wcons _ ha) (wcons _ hb) (Derives.eqRefl _) h
    have h2 := lex_digit_fwd u v a' b' r h1
    exact lex_transport _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) (eq_symm_object (wcons _ hh)) h2
  · apply Derives.impI
    have h : Derives (afterLex p a b r::Γ) (afterLex p a b r) := Derives.hyp (by simp)
    have h1 := lex_transport _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) (wcons _ hh) h
    have h2 := lex_digit_back u v a' b' r h1
    exact lex_transport _ _ r _ _ r (eq_symm_object (wcons _ ha)) (eq_symm_object (wcons _ hb)) (Derives.eqRefl _) h2

theorem lexStep_source {n : Nat} {Γ : List (Form n)} (p a b r : Term n)
    (hr : Derives Γ (boolForm r)) :
    Derives Γ (.and (.imp (beforeLex p a b r) (afterLex p a b r))
      (.imp (afterLex p a b r) (beforeLex p a b r))) := by
  let i := lenT p
  let a' := mspT a (succT i); let b' := mspT b (succT i)
  have hpa : Derives Γ (.or (.eq (mspT a i) (digitT false a')) (.eq (mspT a i) (digitT true a'))) := weak0 (msp_parity_obj a i)
  have hpb : Derives Γ (.or (.eq (mspT b i) (digitT false b')) (.eq (mspT b i) (digitT true b'))) := weak0 (msp_parity_obj b i)
  apply Derives.orE hpa
  · apply Derives.orE (wcons _ hpb)
    · exact lexStep_branch false false p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
    · exact lexStep_branch false true p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
  · apply Derives.orE (wcons _ hpb)
    · exact lexStep_branch true false p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))
    · exact lexStep_branch true true p a b r (Derives.hyp (by simp [i,a',b'])) (Derives.hyp (by simp [i,a',b'])) (wcons _ (wcons _ hr))

def scanT3 {n : Nat} (p a b : Term n) : Term n := ternary oldLoop p a b
def scanLex {n : Nat} (p a b : Term n) : Form n := beforeLex p a b (scanT3 p a b)

-- Exact parameterized recurrence with both original comparison arguments retained.
theorem less_args_Y3 {n : Nat} (p a b : Term n) (t : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appY oldLoop t) =
      scanT3 (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t) a b := by
  unfold appY scanT3 ternary
  change Term.app oldLoop _ = Term.app oldLoop _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

theorem less_args_step3 {n : Nat} (p a b : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases a (fun _=>b))) (appStep oldStep t u) =
      quaternary oldStep (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) t)
        (substTerm (Fin.cases p (Fin.cases a (fun _=>b))) u) a b := by
  unfold appStep quaternary
  change Term.app oldStep _ = Term.app oldStep _
  congr; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l => cases l using Fin.cases <;> rfl

theorem scan_zero3 {n : Nat} (a b : Term n) : Derives [] (.eq (scanT3 C0 a b) C1) := by
  have h : Derives [] (.eq (appY oldLoop z) C1) := scan_zero_rec oldStep
  have hs := Derives.sub (Fin.cases (C0:Term n) (Fin.cases a (fun _=>b))) h
  simpa only [List.map_nil,subst,less_args_Y3,subst_zero_hist,subst_const_one] using hs

theorem scan_even3 {n : Nat} (p a b : Term n) : Derives []
    (.imp (.not (.eq p C0)) (.eq (scanT3 (mul two p) a b) (quaternary oldStep (scanT3 p a b) p a b))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s (scan_even_rec oldStep oldStep_guard)
  rw [←oldLoop_scanC] at hs
  simpa only [List.map_nil,subst,less_args_Y3,less_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,h0,s] using hs

theorem scan_odd3 {n : Nat} (p a b : Term n) : Derives []
    (.eq (scanT3 (succ (mul two p)) a b) (quaternary oldStep (scanT3 p a b) p a b)) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases a (fun _=>b))
  have h0 : s 0=p := rfl
  have hsuc (u : Term 3) : substTerm s (succ u) = succ (substTerm s u) := rfl
  have hs := Derives.sub s (scan_odd_rec oldStep oldStep_guard)
  rw [←oldLoop_scanC] at hs
  simpa only [List.map_nil,subst,less_args_Y3,less_args_step3,subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,h0,s] using hs

theorem scan_bool3 {n : Nat} (p a b : Term n) : Derives [] (boolForm (scanT3 p a b)) := by
  have hb : Derives [] (.le (scanT3 p a b) C1) := by
    exact const_one_bound_apply (.compose C1) oldStep oldStep (Fin.cases p (Fin.cases a (fun _=>b)))
  exact bounded_to_bool orderTrans_source _ hb

theorem scan_congr3 {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) : Derives Γ (.eq (scanT3 p a b) (scanT3 q a b)) := by
  let P : Form (n+1) := .eq (weaken (scanT3 p a b)) (scanT3 (.var 0) (weaken a) (weaken b))
  have hp (t : Term n) : instanceOf P t = .eq (scanT3 p a b) (scanT3 t a b) := by
    unfold P instanceOf subst scanT3
    rw [subst_weaken_term,subst_ternary,subst_weaken_term,subst_weaken_term]; rfl
  rw [←hp q]
  apply Derives.eqReplace P p q he
  rw [hp p]; exact Derives.eqRefl _

-- Exact half-recursion when the actual paid clock is nonzero.
theorem scan_half3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.eq (scanT3 q a b) (quaternary oldStep (scanT3 (ms q one) a b) (ms q one) a b)) := by
  let p := ms q one
  let even := mul two p; let odd := succ even
  have hv : Derives Γ (.or (.eq q even) (.eq q odd)) := by simpa only [msT_eq,mulT_eq] using (weak0 (parity_obj q) : Derives Γ _)
  apply Derives.orE hv
  · have he : Derives (.eq q even::Γ) (.eq q even) := Derives.hyp (by simp)
    have hne : Derives (.eq q even::Γ) (.not (.eq p C0)) := by
      apply Derives.notI
      have ht : Derives (.eq p C0::.eq q even::Γ) (.eq p C0) := Derives.hyp (by simp)
      have hc : Derives (.eq p C0::.eq q even::Γ) (.eq (mulT C2 p) (mulT C2 C0)) := binary_congr_right .mul C2 p C0 ht
      have h2 : Derives (.eq p C0::.eq q even::Γ) (.eq even (mul two z)) := by simpa only [mulT_eq] using hc
      have h3 : Derives (.eq p C0::.eq q even::Γ) (.eq (mul two z) z) := by
        simpa only [mulT_eq] using (weak0 (mul_zero_obj (C2:Term n)) : Derives (.eq p C0::.eq q even::Γ) _)
      exact Derives.notE (wcons _ (wcons _ hn)) (eq_trans_obj (wcons _ he) (eq_trans_obj h2 h3))
    exact eq_trans_obj (scan_congr3 _ _ _ _ he) (Derives.impE (weak0 (scan_even3 p a b)) hne)
  · have he : Derives (.eq q odd::Γ) (.eq q odd) := Derives.hyp (by simp)
    exact eq_trans_obj (scan_congr3 _ _ _ _ he) (weak0 (scan_odd3 p a b))

-- Transport a scan lex state between equal clocks.
theorem scanLex_congr {n : Nat} {Γ : List (Form n)} (p q a b : Term n)
    (he : Derives Γ (.eq p q)) (h : Derives Γ (scanLex p a b)) :
    Derives Γ (scanLex q a b) := by
  have hl := unary_congr_obj .len _ _ he
  exact lex_transport _ _ _ _ _ _
    (binary_congr_right .msp a _ _ hl) (binary_congr_right .msp b _ _ hl)
    (scan_congr3 p q a b he) h

-- Complete invariant step on the actual nonzero paid clock.
theorem scan_step_lex3 {n : Nat} {Γ : List (Form n)} (q a b : Term n)
    (hn : Derives Γ (.not (.eq q C0))) :
    Derives Γ (.and (.imp (scanLex (ms q one) a b) (scanLex q a b))
      (.imp (scanLex q a b) (scanLex (ms q one) a b))) := by
  let p := ms q one
  let r := scanT3 p a b
  have hl : Derives Γ (.eq (lenT q) (succT (lenT p))) := by
    simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
  have hs := scan_half3 q a b hn
  have ht := lexStep_source p a b r (weak0 (scan_bool3 p a b) : Derives Γ (boolForm r))
  have ha := binary_congr_right .msp a _ _ hl
  have hb := binary_congr_right .msp b _ _ hl
  apply Derives.andI
  · apply Derives.impI
    have h : Derives (scanLex p a b::Γ) (scanLex p a b) := Derives.hyp (by simp)
    have h1 := Derives.impE (Derives.andL (wcons _ ht)) h
    exact lex_transport _ _ _ _ _ _ (eq_symm_object (wcons _ ha)) (eq_symm_object (wcons _ hb)) (eq_symm_object (wcons _ hs)) h1
  · apply Derives.impI
    have h : Derives (scanLex q a b::Γ) (scanLex q a b) := Derives.hyp (by simp)
    have h1 := lex_transport _ _ _ _ _ _ (wcons _ ha) (wcons _ hb) (wcons _ hs) h
    exact Derives.impE (Derives.andR (wcons _ ht)) h1

def lexInv {n : Nat} (p a b : Term n) : Form n :=
  .and (.imp (.le a b) (scanLex p a b)) (.imp (scanLex p a b) (.le a b))

theorem lex_base_fwd {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (.le a b)) : Derives Γ (scanLex C0 a b) := by
  have ha := eq_trans_obj (binary_congr_right .msp a (lenT C0) C0 (len_zero_obj)) (msp_zero_obj a)
  have hb := eq_trans_obj (binary_congr_right .msp b (lenT C0) C0 (len_zero_obj)) (msp_zero_obj b)
  have hs := scan_zero3 a b
  have hl : Derives Γ (lexF a b C1) := by
    apply Derives.orE (weak0 (em_obj (.eq a b)))
    · exact lex_eq_intro a b C1 (Derives.hyp (by simp)) (Derives.eqRefl _)
    · exact lex_of_strict a b C1 (Derives.andI (wcons _ h) (Derives.hyp (by simp)))
  exact lex_transport _ _ _ _ _ _ (eq_symm_object (weak0 ha)) (eq_symm_object (weak0 hb))
    (eq_symm_object (weak0 hs)) hl

theorem lex_base_back {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (h : Derives Γ (scanLex C0 a b)) : Derives Γ (.le a b) := by
  have ha := eq_trans_obj (binary_congr_right .msp a (lenT C0) C0 (len_zero_obj)) (msp_zero_obj a)
  have hb := eq_trans_obj (binary_congr_right .msp b (lenT C0) C0 (len_zero_obj)) (msp_zero_obj b)
  have hs := scan_zero3 a b
  have ht : Derives Γ (lexF a b C1) := lex_transport _ _ _ _ _ _ (weak0 ha) (weak0 hb) (weak0 hs) h
  apply Derives.orE ht
  · have hh:Derives (strictF a b::Γ) (strictF a b):=Derives.hyp (by simp)
    exact Derives.andL hh
  · have hh:Derives (.and (.eq a b) (.eq C1 C1)::Γ) (.and (.eq a b) (.eq C1 C1)):=Derives.hyp (by simp)
    exact replace_le_right (Derives.andL hh) (weak0 (refl_source a))

theorem lex_inv_base {n : Nat} (a b : Term n) : Derives [] (lexInv C0 a b) := by
  apply Derives.andI <;> apply Derives.impI
  · exact lex_base_fwd a b (Derives.hyp (by simp))
  · exact lex_base_back a b (Derives.hyp (by simp))

theorem lex_inv_half {n : Nat} (p a b : Term n) :
    Derives [] (.imp (lexInv (ms p one) a b) (lexInv p a b)) := by
  apply Derives.impI
  let q := ms p one
  have hi : Derives [lexInv q a b] (lexInv q a b) := Derives.hyp (by simp)
  apply Derives.orE (weak0 (em_obj (.eq p C0)))
  · let Γ : List (Form n) := [.eq p C0, lexInv q a b]
    have he : Derives Γ (.eq p C0) := Derives.hyp (by simp [Γ])
    apply Derives.andI <;> apply Derives.impI
    · exact scanLex_congr C0 p a b (eq_symm_object (wcons _ he)) (lex_base_fwd a b (Derives.hyp (by simp)))
    · exact lex_base_back a b (scanLex_congr p C0 a b (wcons _ he) (Derives.hyp (by simp)))
  · let Γ : List (Form n) := [.not (.eq p C0),lexInv q a b]
    have hn : Derives Γ (.not (.eq p C0)) := Derives.hyp (by simp [Γ])
    have hs := scan_step_lex3 p a b hn
    have hh : Derives Γ (lexInv q a b) := wcons _ hi
    apply Derives.andI <;> apply Derives.impI
    · have ht : Derives (.le a b::Γ) (.le a b) := Derives.hyp (by simp)
      have h1 := Derives.impE (Derives.andL (wcons _ hh)) ht
      exact Derives.impE (Derives.andL (wcons _ hs)) h1
    · have ht : Derives (scanLex p a b::Γ) (scanLex p a b) := Derives.hyp (by simp)
      have h1 := Derives.impE (Derives.andR (wcons _ hs)) ht
      exact Derives.impE (Derives.andR (wcons _ hh)) h1

def strictOpen {n : Nat} (a b : Term n) : OpenFormula n := .and (.le a b) (.not (.eq a b))
def lexOpen {n : Nat} (a b r : Term n) : OpenFormula n :=
  .or (strictOpen a b) (.and (.eq a b) (.eq r C1))
def scanLexOpen {n : Nat} (p a b : Term n) : OpenFormula n :=
  lexOpen (mspT a (lenT p)) (mspT b (lenT p)) (scanT3 p a b)
def invOpen3 : OpenFormula 3 :=
  .and (.imp (.le (.var 1) (.var 2)) (scanLexOpen (.var 0) (.var 1) (.var 2)))
       (.imp (scanLexOpen (.var 0) (.var 1) (.var 2)) (.le (.var 1) (.var 2)))

theorem inv3_base : Derives [] (pindBase invOpen3) := by
  have hh := lex_inv_base (.var 0 : Term 2) (.var 1)
  simpa only [pindBase,invOpen3,scanLexOpen,lexOpen,strictOpen,embedOpen,instanceOf,subst,scanT3,
    subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,plug,lexInv,scanLex,beforeLex,lexF,strictF,mspT] using hh

theorem inv3_step : Derives [] (.all (.imp (pindParent invOpen3) (embedOpen invOpen3))) := by
  apply Derives.allI
  have he : pindParent invOpen3 = lexInv (ms (.var 0) one) (.var 1 : Term 3) (.var 2) := by
    unfold pindParent invOpen3 scanLexOpen lexOpen strictOpen lexInv scanLex beforeLex lexF strictF scanT3
    simp only [embedOpen,subst,subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,mspT]; rfl
  rw [he]
  exact lex_inv_half (.var 0 : Term 3) (.var 1) (.var 2)

theorem all_paid_lex : Derives [] (.all (embedOpen invOpen3)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction invOpen3)) inv3_base) inv3_step

theorem paid_lex_at {n : Nat} (p a b : Term n) : Derives [] (lexInv p a b) := by
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have hs := Derives.sub s all_paid_lex
  have he := Derives.allE p hs
  have hform : instanceOf (subst (liftSub s) (embedOpen invOpen3)) p = lexInv p a b := by
    unfold invOpen3 scanLexOpen lexOpen strictOpen lexInv scanLex beforeLex lexF strictF scanT3 instanceOf
    simp only [embedOpen,subst,subst_ternary,subst_binary,subst_lenT,subst_const_one,substTerm,mspT]
    -- Exact substitutions at the two retained parameters.
    have h0 : liftSub s 0 = (.var 0 : Term (n+1)) := rfl
    have h1 : liftSub s 1 = weaken a := rfl
    have h2 : liftSub s 2 = weaken b := rfl
    simp only [h0,h1,h2,subst_weaken_term,substTerm,plug]; rfl
  simpa only [List.map_nil,hform] using he


-- Exact old clockAdd saturation from historical Z2163 combined carrier.
def oldClock {n:Nat}(a b:Term n):Term n:=binary ATG.BinaryPVIteration.clockAdd a b
theorem oldClock_expand {n:Nat}(a b:Term n):Derives [] (.eq (oldClock a b) (mspT (Z2163.weight a b) C1)):=by
  let t : Term 2:=ms (mul (sh (.var 0) one) (sh (.var 1) one)) one
  let s : Sub 2 n:=Fin.cases a (fun _=>b)
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he : substTerm s t=mspT (Z2163.weight a b) C1:=by
    unfold t Z2163.weight
    rw [←msT_eq,←mulT_eq,←Z2163.smashT_eq,←Z2163.smashT_eq]
    change substTerm s (mspT (mulT (smashT (.var 0) C1) (smashT (.var 1) C1)) C1)=_
    simp only [mspT,mulT,smashT,subst_binary,subst_const_one,substTerm,s]
    rfl
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,oldClock,ATG.BinaryPVIteration.clockAdd,t,binary,s] using ht

theorem lenOne {m : Nat} : Derives [] (.eq (lenT (C1:Term m)) C1) := by
  have hhalf : Derives [] (.eq (mspT (C1:Term m) C1) C0) :=
    digit_half_at true C1 C0 (unary_congr_obj .succ _ _ (eq_symm_object (mul_zero_obj C2)))
  have hl := Derives.impE (len_half_obj (C1:Term m)) (succ_ne_zero_obj C0)
  exact eq_trans_obj hl (unary_congr_obj .succ _ _ (eq_trans_obj (unary_congr_obj .len _ _ hhalf) len_zero_obj))

theorem oldClock_len {n:Nat}(a b:Term n):Derives [] (.eq (lenT (oldClock a b)) (addT (lenT a) (lenT b))):=by
  let q:=Z2163.combined a b
  let W:=Z2163.weight a b
  let j:=lenT q
  have hc:=Z2163.combined_exact a b
  have ht:Derives [] (.eq (mspT W j) C1):=eq_trans_obj
    (binary_congr_left .msp W _ j (eq_symm_object (Derives.andR hc))) (Z2163.smash_top_tail q)
  have hj:Derives [] (.le j (lenT W)):=by
    apply Derives.orE (total_source j (lenT W))
    · exact Derives.hyp (by simp)
    · have h:Derives [.le (lenT W) j] (.le (lenT W) j):=Derives.hyp (by simp)
      have hz:=Derives.impE (weak0 (zeroPersist_at W (lenT W) j))
        (Derives.andI h (weak0 (self_saturation_source W)))
      exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object hz) (weak0 ht)))
  have hn:Derives [] (.not (.eq W C0)):=by
    apply Derives.notI
    have he:Derives [.eq W C0] (.eq W C0):=Derives.hyp (by simp)
    have hz:=eq_trans_obj (binary_congr_left .msp W C0 j he)
      (Derives.impE (weak0 (zeroPersist_at C0 C0 j))
        (Derives.andI (weak0 (zero_le_term j)) (weak0 (msp_zero_obj C0))))
    exact zero_one_false (eq_trans_obj (eq_symm_object hz) (weak0 ht))
  have hl:=Derives.impE (Z2163.tailLen W j) hj
  have he:=eq_trans_obj (unary_congr_obj .len _ _ ht) lenOne
  have hl2:=eq_trans_obj hl (eq_trans_obj (binary_congr_right .add j _ _ he)
    (eq_trans_obj (add_succ_obj j C0) (unary_congr_obj .succ _ _ (add_zero_obj j))))
  have hh:=Derives.impE (len_half_obj W) hn
  have hs:=succ_inj_source _ _ (eq_trans_obj (eq_symm_object hh) hl2)
  exact eq_trans_obj (unary_congr_obj .len _ _ (oldClock_expand a b))
    (eq_trans_obj hs (Derives.andL hc))

theorem oldClock_satA {n:Nat}(a b:Term n):Derives [] (.eq (mspT a (lenT (oldClock a b))) C0):=by
  have hl:=oldClock_len a b
  have hz:=Derives.impE (zeroPersist_at a (lenT a) (addT (lenT a) (lenT b)))
    (Derives.andI (Derives.andL (addBounds_source (lenT a) (lenT b))) (self_saturation_source a))
  exact eq_trans_obj (binary_congr_right .msp a _ _ hl) hz
theorem oldClock_satB {n:Nat}(a b:Term n):Derives [] (.eq (mspT b (lenT (oldClock a b))) C0):=by
  have hl:=oldClock_len a b
  have hz:=Derives.impE (zeroPersist_at b (lenT b) (addT (lenT a) (lenT b)))
    (Derives.andI (Derives.andR (addBounds_source (lenT a) (lenT b))) (self_saturation_source b))
  exact eq_trans_obj (binary_congr_right .msp b _ _ hl) hz

def oldLeT {n:Nat}(a b:Term n):Term n:=binary oldLe a b
theorem oldLe_expand {n:Nat}(a b:Term n):Derives [] (.eq (oldLeT a b) (scanT3 (oldClock a b) a b)):=by
  let t:Term 2:=.app oldLoop ![.app ATG.BinaryPVIteration.clockAdd ![.var 0,.var 1],.var 0,.var 1]
  let s:Sub 2 n:=Fin.cases a (fun _=>b)
  have ht:=Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  have he:substTerm s t=scanT3 (oldClock a b) a b:=by
    unfold t scanT3 oldClock
    change Term.app oldLoop _ = Term.app oldLoop _
    congr; funext j; cases j using Fin.cases with
    | zero=>
      change substTerm s (.app ATG.BinaryPVIteration.clockAdd ![.var 0,.var 1])=binary ATG.BinaryPVIteration.clockAdd a b
      change Term.app ATG.BinaryPVIteration.clockAdd _=Term.app ATG.BinaryPVIteration.clockAdd _
      congr; funext i; cases i using Fin.cases with
      | zero=>rfl
      | succ i=>have hi:i=0:=Subsingleton.elim i 0;subst i;rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>have hj:j=0:=Subsingleton.elim j 0;subst j;rfl
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,oldLeT,oldLe,ATG.BinaryPVCompare.leCode,t,binary,s] using ht

theorem oldLe_correct {n:Nat}(a b:Term n):Derives [] (.and
    (.imp (.eq (oldLeT a b) C1) (.le a b)) (.imp (.le a b) (.eq (oldLeT a b) C1))):=by
  let q:=oldClock a b
  let r:=scanT3 q a b
  have hx:=oldClock_satA a b;have hy:=oldClock_satB a b
  have he:=oldLe_expand a b;have hi:=paid_lex_at q a b
  apply Derives.andI
  · apply Derives.impI
    have h:Derives [.eq (oldLeT a b) C1] (.eq (oldLeT a b) C1):=Derives.hyp (by simp)
    have hr:Derives [.eq (oldLeT a b) C1] (.eq r C1):=eq_trans_obj (eq_symm_object (weak0 he)) h
    have hl:=lex_eq_intro C0 C0 r (Derives.eqRefl _) hr
    have ht:=lex_transport _ _ _ _ _ _ (eq_symm_object (weak0 hx)) (eq_symm_object (weak0 hy)) (Derives.eqRefl _) hl
    exact Derives.impE (Derives.andR (weak0 hi)) ht
  · apply Derives.impI
    have h:Derives [.le a b] (.le a b):=Derives.hyp (by simp)
    have ht:=Derives.impE (Derives.andL (weak0 hi)) h
    have hl:Derives [.le a b] (lexF C0 C0 r):=lex_transport _ _ _ _ _ _ (weak0 hx) (weak0 hy) (Derives.eqRefl _) ht
    exact eq_trans_obj (weak0 he) (lex_eq_flag _ _ _ (Derives.eqRefl _) hl)
theorem oldLe_boolean {n:Nat}(a b:Term n):Derives [] (boolForm (oldLeT a b)) :=
  bool_replace _ _ (eq_symm_object (oldLe_expand a b)) (scan_bool3 (oldClock a b) a b)

theorem oldCap_exact {n:Nat}(B v:Term n):Derives [] (.eq (chooseOld (oldLeT v B) v B) (capT B v)):=by
  apply Derives.orE (total_source v B)
  · have h:Derives [.le v B] (.le v B):=Derives.hyp (by simp)
    have h1:=Derives.impE (Derives.andR (weak0 (oldLe_correct v B))) h
    exact eq_trans_obj (old_choose_bool _ v B true h1)
      (eq_symm_object (Derives.impE (weak0 (cap_small B v)) h))
  · have h:Derives [.le B v] (.le B v):=Derives.hyp (by simp)
    apply Derives.orE (weak0 (oldLe_boolean v B))
    · have h0:Derives [.eq (oldLeT v B) C0,.le B v] (.eq (oldLeT v B) C0):=Derives.hyp (by simp)
      exact eq_trans_obj (old_choose_bool _ v B false h0)
        (eq_symm_object (Derives.impE (weak0 (cap_large B v)) (wcons _ h)))
    · have h1:Derives [.eq (oldLeT v B) C1,.le B v] (.eq (oldLeT v B) C1):=Derives.hyp (by simp)
      have hv:=Derives.impE (Derives.andL (weak0 (oldLe_correct v B))) h1
      exact eq_trans_obj (old_choose_bool _ v B true h1)
        (eq_symm_object (Derives.impE (weak0 (cap_small B v)) hv))

abbrev paidStep:=D2034.paidStep
abbrev paidCode:=D2034.paidCode
abbrev paidB:=D2034.paidB
abbrev paidG:=D2034.paidG
def paidT {n:Nat}(q b B:Term n):Term n:=ternary paidCode q b B

theorem paidStep_exact {n:Nat}(r p b B:Term n):Derives [] (.eq (quaternary paidStep r p b B) (capT B (mulT b r))):=by
  let t:Term 4:=.app D2034.paidH (Fin.cases (.var 0) (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ)))
  let s:Sub 4 n:=Fin.cases r (Fin.cases p (Fin.cases b (fun _=>B)))
  have ht:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  have he : substTerm s t=quaternary D2034.paidH r (lenT p) b B:=by
    unfold t quaternary
    change Term.app D2034.paidH _=Term.app D2034.paidH _
    congr; funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases <;>rfl
  have h1:Derives [] (.eq (quaternary paidStep r p b B) (quaternary D2034.paidH r (lenT p) b B)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,quaternary,paidStep,D2034.paidStep,ATG.BinaryPVIteration.stepCode,t,s] using ht
  let t2:Term 4:=D2034.stepT (.var 2) (.var 3) (.var 0)
  let s2:Sub 4 n:=Fin.cases r (Fin.cases (lenT p) (Fin.cases b (fun _=>B)))
  have ht2:=Derives.sub s2 (Derives.ax (Ax.term t2):Derives [] (embedOpen (termAxiom t2)))
  have hform:Derives [] (.eq (quaternary D2034.paidH r (lenT p) b B) (substTerm s2 t2)):=by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,quaternary,D2034.paidH,t2,s2] using ht2
  have hterm:substTerm s2 t2=chooseOld (oldLeT (mulT b r) B) (mulT b r) B:=by
    have hc {m:Nat}(x y w:Term m):ATG.BinaryPVSelect.chooseT x y w=chooseOld x y w:=by
      unfold ATG.BinaryPVSelect.chooseT chooseOld ternary
      congr; funext j; cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>have hj:j=0:=Subsingleton.elim j 0;subst j;rfl
    have hb {m:Nat}(x y:Term m):ATG.BinaryPVCompare.leT x y=oldLeT x y:=by
      unfold ATG.BinaryPVCompare.leT oldLeT binary
      congr; funext j; cases j using Fin.cases with
      | zero=>rfl
      | succ j=>have hj:j=0:=Subsingleton.elim j 0;subst j;rfl
    unfold t2 D2034.stepT
    rw [hc,hb,←mulT_eq]
    simp only [chooseOld,subst_ternary,oldLeT,mulT,subst_binary,substTerm,s2]
    rfl
  rw [hterm] at hform
  exact eq_trans_obj (eq_trans_obj h1 hform) (oldCap_exact B (mulT b r))

theorem oldBound_exact {n : Nat} (q b B : Term n) :
    Derives [] (.eq (ternary paidB q b B) B) := by
  let t : Term 3 := .var 2
  have h := Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) (Derives.ax (Ax.term t) :
    Derives [] (embedOpen (termAxiom t)))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,substTerm,t] using h

theorem paid_bound_canonical :
    Derives [] (.le (appY paidCode (.var 0)) (appY paidB (.var 0))) := by
  change Derives [] (embedOpen (.le (appY paidCode (.var 0)) (appY paidB (.var 0))))
  apply Derives.ax
  exact Ax.notation paidG paidStep paidStep paidB _ (by simp [notationAxioms,paidCode,D2034.paidCode,yVar])

theorem paid_bound {n : Nat} (q b B : Term n) : Derives [] (.le (paidT q b B) B) := by
  have h := Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) paid_bound_canonical
  have h0 : (Fin.cases q (Fin.cases b (fun _=>B)) : Sub 3 n) 0=q := rfl
  have h' : Derives [] (.le (paidT q b B) (ternary paidB q b B)) := by
    simpa only [List.map_nil,subst,wit_args_Y,substTerm,h0,paidT] using h
  exact replace_le_right (oldBound_exact q b B) h'

theorem oldBase_formula {n : Nat} (b B : Term n) :
    Derives [] (.eq (binary paidG b B) C1) := by
  have h := Derives.sub (Fin.cases b (fun _=>B)) (Derives.ax (Ax.term (C1 : Term 2)) :
    Derives [] (embedOpen (termAxiom (C1 : Term 2))))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,subst_const_one] using h

theorem paid_zero {n : Nat} (b B : Term n) :
    Derives [] (.imp (.le C1 B) (.eq (paidT C0 b B) C1)) := by
  have h : Derives [] (.imp (.le (appBase paidG) (appY paidB z))
      (.eq (appY paidCode z) (appBase paidG))) := by
    change Derives [] (embedOpen (.imp (.le (appBase paidG) (appY paidB z))
      (.eq (appY paidCode z) (appBase paidG))))
    apply Derives.ax
    exact Ax.notation paidG paidStep paidStep paidB _ (by simp [notationAxioms,paidCode,D2034.paidCode,yVar])
  have h' := Derives.sub (Fin.cases (C0:Term n) (Fin.cases b (fun _=>B))) h
  have he : Derives [] (.imp (.le (binary paidG b B) (ternary paidB C0 b B))
      (.eq (paidT C0 b B) (binary paidG b B))) := by
    have hs : substTerm (Fin.cases (C0:Term n) (Fin.cases b (fun _=>B))) (appBase paidG) =
      binary paidG b B := by
      unfold appBase binary
      change Term.app paidG _ = Term.app paidG _
      rfl
    simpa only [List.map_nil,subst,subst_zero_hist,wit_args_Y,hs,paidT] using h'
  apply Derives.impI
  have hB : Derives [.le C1 B] (.le C1 B) := Derives.hyp (by simp)
  have hg := replace_le_right (eq_symm_object (weak0 (oldBound_exact C0 b B)))
    (replace_le_left (eq_symm_object (weak0 (oldBase_formula b B))) hB)
  exact eq_trans_obj (Derives.impE (weak0 he) hg) (weak0 (oldBase_formula b B))

theorem oldGuard {n : Nat} (p b B : Term n) :
    Derives [] (.le (quaternary paidStep (paidT p b B) p b B) B) :=
  replace_le_left (eq_symm_object (paidStep_exact _ _ _ _)) (Derives.andL (cap_bound B (mulT b (paidT p b B))))

theorem oldAppY3_exact (f : Code 3) (t : Term 3) :
    appY f t = ternary f t (.var 1) (.var 2) := by
  unfold appY ternary
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      have he : j=0 := by apply Fin.ext; omega
      subst j; rfl

theorem oldAppStep3_exact (f : Code 4) (t u : Term 3) :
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

theorem oldEven_canonical : Derives [] (.imp (.not (.eq (.var 0) z))
  (.eq (appY paidCode (mul two (.var 0))) (appStep paidStep (appY paidCode (.var 0)) (.var 0)))) := by
  have ha : Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z))
    (.le (appStep paidStep (appY paidCode (.var 0)) (.var 0)) (appY paidB (mul two (.var 0)))))
    (.eq (appY paidCode (mul two (.var 0))) (appStep paidStep (appY paidCode (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation paidG paidStep paidStep paidB _ (by simp [notationAxioms,paidCode,D2034.paidCode,yVar])
  have hg : Derives [] (.le (appStep paidStep (appY paidCode (.var 0)) (.var 0)) (appY paidB (mul two (.var 0)))) :=
    by
      rw [oldAppStep3_exact,oldAppY3_exact,oldAppY3_exact]
      exact replace_le_right (eq_symm_object (oldBound_exact (mul two (.var 0 : Term 3)) (.var 1) (.var 2)))
        (oldGuard (.var 0 : Term 3) (.var 1) (.var 2))
  apply Derives.impI
  exact Derives.impE (weak0 ha) (Derives.andI (Derives.hyp (by simp [embedOpen])) (weak0 hg))

theorem oldOdd_canonical : Derives [] (.eq (appY paidCode (succ (mul two (.var 0))))
  (appStep paidStep (appY paidCode (.var 0)) (.var 0))) := by
  have ha : Derives [] (embedOpen (.imp
    (.le (appStep paidStep (appY paidCode (.var 0)) (.var 0)) (appY paidB (succ (mul two (.var 0)))))
    (.eq (appY paidCode (succ (mul two (.var 0)))) (appStep paidStep (appY paidCode (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation paidG paidStep paidStep paidB _ (by simp [notationAxioms,paidCode,D2034.paidCode,yVar])
  have hg : Derives [] (.le (appStep paidStep (appY paidCode (.var 0)) (.var 0)) (appY paidB (succ (mul two (.var 0))))) :=
    by
      rw [oldAppStep3_exact,oldAppY3_exact,oldAppY3_exact]
      exact replace_le_right (eq_symm_object (oldBound_exact (succ (mul two (.var 0 : Term 3))) (.var 1) (.var 2)))
        (oldGuard (.var 0 : Term 3) (.var 1) (.var 2))
  exact Derives.impE ha hg

theorem oldArgs_step {n : Nat} (p b B : Term n) (t u : Term 3) :
    substTerm (Fin.cases p (Fin.cases b (fun _=>B))) (appStep paidStep t u) =
      quaternary paidStep (substTerm (Fin.cases p (Fin.cases b (fun _=>B))) t)
        (substTerm (Fin.cases p (Fin.cases b (fun _=>B))) u) b B := by
  unfold appStep quaternary
  change Term.app paidStep _ = Term.app paidStep _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases <;> rfl

theorem paid_even {n : Nat} (p b B : Term n) :
    Derives [] (.imp (.not (.eq p C0)) (.eq (paidT (mulT C2 p) b B) (capT B (mulT b (paidT p b B))))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases b (fun _=>B))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s oldEven_canonical
  have h' : Derives [] (.imp (.not (.eq p C0))
      (.eq (paidT (mulT C2 p) b B) (quaternary paidStep (paidT p b B) p b B))) := by
    simpa only [List.map_nil,subst,wit_args_Y,oldArgs_step,subst_mul_hist,subst_two_hist,
      subst_zero_hist,substTerm,h0,paidT,mulT_eq,s] using hs
  apply Derives.impI
  exact eq_trans_obj (Derives.impE (weak0 h') (Derives.hyp (by simp)))
    (weak0 (paidStep_exact _ _ _ _))

theorem paid_odd {n : Nat} (p b B : Term n) :
    Derives [] (.eq (paidT (succT (mulT C2 p)) b B) (capT B (mulT b (paidT p b B)))) := by
  let s : Sub 3 n := Fin.cases p (Fin.cases b (fun _=>B))
  have h0 : s 0=p := rfl
  have hs := Derives.sub s oldOdd_canonical
  have hsucc (t : Term 3) : substTerm s (succ t)=succT (substTerm s t) := rfl
  have h' : Derives [] (.eq (paidT (succT (mulT C2 p)) b B)
      (quaternary paidStep (paidT p b B) p b B)) := by
    simpa only [List.map_nil,subst,wit_args_Y,oldArgs_step,subst_mul_hist,subst_two_hist,
      hsucc,substTerm,h0,paidT,mulT_eq,s] using hs
  exact eq_trans_obj h' (paidStep_exact _ _ _ _)

theorem paid_congr {n : Nat} {Γ : List (Form n)} (q p b B : Term n)
    (he : Derives Γ (.eq q p)) : Derives Γ (.eq (paidT q b B) (paidT p b B)) := by
  let P : Form (n+1) := .eq (weaken (paidT q b B)) (paidT (.var 0) (weaken b) (weaken B))
  have hp (t : Term n) : instanceOf P t = .eq (paidT q b B) (paidT t b B) := by
    unfold P instanceOf subst; rw [subst_weaken_term]
    simp only [paidT,subst_ternary,subst_weaken_term,substTerm]
    rfl
  rw [←hp p]
  apply Derives.eqReplace P q p he
  rw [hp q]; exact Derives.eqRefl _

-- The recurrence is unconditional on every nonzero actual carrier, with
-- no unstated notation guard; cap bound is now actually proved above.
theorem paid_half {n : Nat} (q b B : Term n) :
    Derives [] (.imp (.not (.eq q C0))
      (.eq (paidT q b B) (capT B (mulT b (paidT (mspT q C1) b B))))) := by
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
    exact eq_trans_obj (paid_congr q _ b B he) (Derives.impE (weak0 (paid_even p b B)) hn')
  · have he : Derives (.eq q (succT (mulT C2 p))::Γ) (.eq q (succT (mulT C2 p))) := Derives.hyp (by simp)
    exact eq_trans_obj (paid_congr q _ b B he) (weak0 (paid_odd p b B))


def recurrenceF {n:Nat}(q b B:Term n):Form n:=
  .imp (.le C1 B) (.eq (paidT q b B) (D2154.cappedT q b B))
def recurrenceO : OpenFormula 3 :=
  .imp (.le C1 (.var 2)) (.eq (paidT (.var 0) (.var 1) (.var 2)) (D2154.cappedT (.var 0) (.var 1) (.var 2)))
theorem recurrence_base {n:Nat}(b B:Term n):Derives [] (recurrenceF C0 b B):=by
  apply Derives.impI
  have h:Derives [.le C1 B] (.le C1 B):=Derives.hyp (by simp)
  exact eq_trans_obj (Derives.impE (weak0 (paid_zero b B)) h)
    (eq_symm_object (Derives.impE (weak0 (D2154.capped_zero b B)) h))
theorem recurrence_half {n:Nat}(q b B:Term n):
    Derives [] (.imp (recurrenceF (mspT q C1) b B) (recurrenceF q b B)):=by
  apply Derives.impI; apply Derives.impI
  let p:=mspT q C1
  let Γ:List (Form n):=[.le C1 B,recurrenceF p b B]
  have hB:Derives Γ (.le C1 B):=Derives.hyp (by simp [Γ])
  have ih:Derives Γ (recurrenceF p b B):=Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have he:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
    exact eq_trans_obj (paid_congr q C0 b B he)
      (eq_trans_obj (Derives.impE (weak0 (recurrence_base b B)) (wcons _ hB))
        (eq_symm_object (D2154.capped_congr q C0 b B he)))
  · have hn:Derives (.not (.eq q C0)::Γ) (.not (.eq q C0)):=Derives.hyp (by simp)
    have hi:=Derives.impE (wcons (.not (.eq q C0)) ih) (wcons (.not (.eq q C0)) hB)
    have hh:=Derives.impE (weak0 (paid_half q b B)) hn
    have hc:=Derives.impE (weak0 (D2154.capped_half q b B)) hn
    have hm:=binary_congr_right .mul b _ _ hi
    exact eq_trans_obj hh (eq_trans_obj (capValue_congr B _ _ hm) (eq_symm_object hc))

theorem recurrence_sub {n m:Nat}(s:Sub n m)(q b B:Term n):
    subst s (recurrenceF q b B)=recurrenceF (substTerm s q) (substTerm s b) (substTerm s B):=by
  simp only [recurrenceF,paidT,D2154.cappedT,subst,subst_ternary,subst_const_one]
theorem recurrence_paid:Derives [] (.all (embedOpen recurrenceO)):=by
  have hE:embedOpen recurrenceO=recurrenceF (.var 0:Term 3) (.var 1) (.var 2):=rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction recurrenceO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,recurrence_sub]
    exact recurrence_base _ _
  · apply Derives.allI
    unfold pindParent; rw [hE,recurrence_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using recurrence_half (.var 0:Term 3) (.var 1) (.var 2)
theorem recurrence_at {n:Nat}(q b B:Term n):Derives [] (recurrenceF q b B):=by
  have h:=reopen_first _ recurrence_paid
  change Derives [] (recurrenceF (.var 0:Term 3) (.var 1) (.var 2)) at h
  have hs:=Derives.sub (Fin.cases q (Fin.cases b (fun _=>B))) h
  rw [recurrence_sub] at hs
  exact hs
theorem archived_recurrence_equivalence:
  Archived.PrintedProvable (Archived.closeAll (recurrenceF (.var 0:Term 3) (.var 1) (.var 2))):=
  exact_archived_transfer _ (recurrence_at _ _ _)
theorem archived_oldComparator:
  Archived.PrintedProvable (Archived.closeAll (.and
    (.imp (.eq (oldLeT (.var 0:Term 2) (.var 1)) C1) (.le (.var 0) (.var 1)))
    (.imp (.le (.var 0) (.var 1)) (.eq (oldLeT (.var 0) (.var 1)) C1)))):=
  exact_archived_transfer _ (oldLe_correct _ _)
#print axioms recurrence_base
#print axioms recurrence_half
#print axioms recurrence_at
#print axioms archived_recurrence_equivalence
#print axioms archived_oldComparator
#print axioms oldCap_exact
#print axioms paidStep_exact
#print axioms paid_zero
#print axioms paid_half
#print axioms oldClock_expand
#print axioms lenOne
#print axioms oldClock_len
#print axioms oldClock_satA
#print axioms oldClock_satB
#print axioms oldLe_expand
#print axioms oldLe_correct
#print axioms oldLe_boolean
#print axioms oldStep_guard
#print axioms scan_zero3
#print axioms scan_even3
#print axioms scan_odd3
#print axioms scan_bool3
#print axioms paid_lex_at
#print axioms old_not_identity
#print axioms old_lsb_identity
#print axioms old_bit_expand
#print axioms old_not_ground
#print axioms old_eqbit_branch
#print axioms oldStep_formula
#print axioms oldStep_digit_result
#print axioms chooseBound_eq
#print axioms old_choose_zero
#print axioms old_choose_one
#print axioms old_choose_bool
end
end R2169
