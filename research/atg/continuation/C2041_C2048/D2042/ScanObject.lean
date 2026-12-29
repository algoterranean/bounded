import BinaryPVProof
import FormedReceipt
import ClockCode

/- Historical object-PV bounds and actual G2036 proof/goal row prefix. -/
namespace D2042
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVDefiningAxioms
open ATG.G2036
noncomputable section

-- Actual object term substitution under a fresh equality-variable context.
theorem subst_weaken_term {n : Nat} (t : Term n) : (a : Term n) →
    substTerm (plug t) (weaken a) = a
  | .var j => rfl
  | .app f ts => by
    change Term.app f (fun j=>substTerm (plug t) (weaken (ts j))) = Term.app f ts
    congr; funext j; exact subst_weaken_term t (ts j)

theorem subst_const_one {n m : Nat} (s : Sub n m) :
    substTerm s (C1 : Term n) = (C1 : Term m) := by
  unfold C1 C0
  simp only [substTerm]
  congr
  funext j
  congr
  funext k
  exact Fin.elim0 k

-- Equality elimination on right-hand side of literal <=.
theorem replace_le_right {n : Nat} {Γ : List (Form n)} {x a b : Term n}
    (he : Derives Γ (.eq a b)) (ha : Derives Γ (.le x a)) : Derives Γ (.le x b) := by
    let p : Form (n+1) := .le (weaken x) (.var 0)
    have hpa : instanceOf p a = .le x a := by
      unfold p instanceOf subst; rw [subst_weaken_term]; rfl
    have hpb : instanceOf p b = .le x b := by
      unfold p instanceOf subst; rw [subst_weaken_term]; rfl
    rw [←hpb]
    apply Derives.eqReplace p a b he
    rwa [hpa]

-- Formed recurrence with constant bound C1: genuine notation axiom yields
-- bound by the composed symbol; actual term axiom eliminates composition.
theorem const_one_bound {r : Nat} (g : Code r) (h0 h1 : Code (r+2)) :
    Derives [] (.le (.app (.notation g h0 h1 (.compose C1)) (vars (r+1))) C1) := by
  let b : Code (r+1) := .compose C1
  let f := Code.notation g h0 h1 b
  have h : Derives [] (embedOpen (.le (appY f (.var 0)) (appY b (.var 0)))) := by
    apply Derives.ax
    exact Ax.notation g h0 h1 b _ (by simp [notationAxioms,f,yVar])
  have hv : (Fin.cases (.var 0 : Term (r+1)) (xVars r)) = vars (r+1) := by
    funext j; cases j using Fin.cases <;> rfl
  have hh : Derives [] (.le (.app f (vars (r+1))) (.app b (vars (r+1)))) := by
    simpa only [embedOpen,appY,hv] using h
  have he : Derives [] (.eq (.app b (vars (r+1))) C1) := by
    exact Derives.ax (Ax.term C1)
  exact replace_le_right he hh

-- Uniform substitution of actual terms into bound, real historical Derives.sub.
theorem subst_app_vars {n m : Nat} (s : Sub n m) (f : Code n) :
    substTerm s (.app f (vars n)) = .app f s := by rfl

theorem const_one_bound_apply {r n : Nat} (g : Code r) (h0 h1 : Code (r+2))
    (args : Fin (r+1)→Term n) :
    Derives [] (.le (.app (.notation g h0 h1 (.compose C1)) args) C1) := by
  have h := Derives.sub args (const_one_bound g h0 h1)
  simpa only [List.map_nil,subst,subst_app_vars,subst_const_one] using h

-- These are all actual G2036 bit expressions. Their unconditional ≤1 is
-- obtained from syntax, even in nonstandard models; no evaluator truth rule.
theorem bit_bound {n : Nat} (t : Term n) : Derives [] (.le (unary bit0Code t) C1) :=
  const_one_bound_apply .zero (.compose C0) (.compose C1) (fun _=>t)
theorem zero_bound {n : Nat} (t : Term n) : Derives [] (.le (zeroT t) C1) :=
  const_one_bound_apply (.compose C1) (.compose C0) (.compose C0) (fun _=>t)
theorem neg_bound {n : Nat} (t : Term n) : Derives [] (.le (negT t) C1) := bit_bound _
theorem xor_bound {n : Nat} (a b : Term n) : Derives [] (.le (xorT a b) C1) := bit_bound _
theorem or_bound {n : Nat} (a b : Term n) : Derives [] (.le (ATG.G2036.orT a b) C1) := bit_bound _
theorem eq_bit_bound {n : Nat} (a b : Term n) : Derives [] (.le (ATG.G2036.eqBitT a b) C1) := bit_bound _

theorem proof_scan_bound {n : Nat} (args : Fin 6→Term n) : Derives [] (.le (.app proofScan args) C1) :=
  const_one_bound_apply (.compose C1) proofStep proofStep args

theorem base_scan_bound {n : Nat} (args : Fin 4→Term n) : Derives [] (.le (.app baseScan args) C1) :=
  const_one_bound_apply (.compose C1) baseStep baseStep args

theorem goal_scan_bound {n : Nat} (args : Fin 5→Term n) : Derives [] (.le (.app goalScan args) C1) :=
  const_one_bound_apply (.compose C1) goalStep goalStep args

theorem eq_symm_object {n : Nat} {Γ : List (Form n)} {a b : Term n}
    (he : Derives Γ (.eq a b)) : Derives Γ (.eq b a) := by
  let p : Form (n+1) := .eq (.var 0) (weaken a)
  have hpa : instanceOf p a = .eq a a := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  have hpb : instanceOf p b = .eq b a := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  rw [←hpb]
  apply Derives.eqReplace p a b he
  rw [hpa]; exact Derives.eqRefl a

theorem replace_le_left {n : Nat} {Γ : List (Form n)} {x a b : Term n}
    (he : Derives Γ (.eq a b)) (ha : Derives Γ (.le a x)) : Derives Γ (.le b x) := by
  let p : Form (n+1) := .le (.var 0) (weaken x)
  have hpa : instanceOf p a = .le a x := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  have hpb : instanceOf p b = .le b x := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  rw [←hpb]
  apply Derives.eqReplace p a b he
  rwa [hpa]

theorem compose_bound {n : Nat} (t : Term n) (h : Derives [] (.le t C1)) :
    Derives [] (.le (.app (.compose t) (vars n)) C1) := by
  exact replace_le_left (eq_symm_object (Derives.ax (Ax.term t))) h

-- Equality and strict comparison Code have actual formed constant-bound
-- scans, then one composition. Bound by 1 proven syntactically throughout.
theorem eq_code_bound : Derives [] (.le (.app ATG.G2036.eqCode (vars 2)) C1) := by
  unfold ATG.G2036.eqCode
  apply compose_bound
  apply const_one_bound_apply (.compose C1) eqStep eqStep

theorem less_code_bound : Derives [] (.le (.app lessCode (vars 2)) C1) := by
  unfold lessCode
  apply compose_bound
  apply const_one_bound_apply (.compose C0) lessStep lessStep

theorem eq_bound {n : Nat} (a b : Term n) : Derives [] (.le (ATG.G2036.eqT a b) C1) := by
  have h := Derives.sub (Fin.cases a (fun _=>b)) eq_code_bound
  simpa only [List.map_nil,subst,subst_app_vars,subst_const_one] using h

theorem less_bound {n : Nat} (a b : Term n) : Derives [] (.le (lessT a b) C1) := by
  have h := Derives.sub (Fin.cases a (fun _=>b)) less_code_bound
  simpa only [List.map_nil,subst,subst_app_vars,subst_const_one] using h

-- Actual G2036 proofStep outer factors, with same raw row fields and checks.
def proofFactors : Term 7 × Term 7 :=
 let i := lenT (.var 1 : Term 7)
 let w : Term 7 := .var 2
 let base : Term 7 := .var 3
 let bc : Term 7 := .var 4
 let rows : Term 7 := .var 5
 let cap : Term 7 := .var 6
 let result := rowField w rows i C0
 let tag := rowField w rows i C1
 let x := rowField w rows i C2
 let y := rowField w rows i C3
 let pivot := rowField w rows i C4
 let u := rowField w rows x C0
 let v := rowField w rows y C0
 let input := mulT (ATG.G2036.eqT tag C0) (mulT (lessT x (lenT bc)) (ATG.G2036.eqT result (sliceT w base x)))
 let res := mulT (ATG.G2036.eqT tag C1) (mulT (mulT (lessT x i) (lessT y i))
                        (quaternary resCode u v result pivot))
 let weak := mulT (ATG.G2036.eqT tag C2) (mulT (lessT x i) (binary weakCode u result))
 (zeroT (mspT result cap),ATG.G2036.orT input (ATG.G2036.orT res weak))

theorem exact_proof_step : proofStep = .compose (mulT (.var 0) (mulT proofFactors.1 proofFactors.2)) := rfl

theorem proof_factor1_bound : Derives [] (.le proofFactors.1 C1) := zero_bound _
theorem proof_factor2_bound : Derives [] (.le proofFactors.2 C1) := or_bound _ _

-- Actual goalStep outer factors.
def goalFactors : Term 6 × Term 6 :=
 let i := lenT (.var 1 : Term 6)
 let w : Term 6 := .var 2
 let rows : Term 6 := .var 3
 let lc : Term 6 := .var 4
 let gs : Term 6 := .var 5
 let j := mulT C2 i
 let idx := sliceT w gs j
 let want := sliceT w gs (succT j)
 (lessT idx (lenT lc),ATG.G2036.eqT want (rowField w rows idx C0))

theorem exact_goal_step : goalStep = .compose (mulT (.var 0) (mulT goalFactors.1 goalFactors.2)) := rfl

theorem goal_factor1_bound : Derives [] (.le goalFactors.1 C1) := less_bound _ _
theorem goal_factor2_bound : Derives [] (.le goalFactors.2 C1) := eq_bound _ _

-- Only this small ordinary arithmetic proof remains to combine the exact
-- factor bounds into a proof of each actual scan step guard.
def mulClosure : Form 2 := .imp (.and (.le (.var 0) C1) (.le (.var 1) C1))
    (.le (mulT (.var 0) (.var 1)) C1)
theorem mul_bound_from {n : Nat} {Γ : List (Form n)} (cl : Derives [] mulClosure)
    (a b : Term n) (ha : Derives Γ (.le a C1)) (hb : Derives Γ (.le b C1)) :
    Derives Γ (.le (mulT a b) C1) := by
  let args : Sub 2 n := Fin.cases a (fun _=>b)
  have h := Derives.sub args cl
  have h0 : args 0 = a := rfl
  have h1 : args 1 = b := rfl
  have hm : substTerm args (mulT (.var 0) (.var 1)) = mulT a b := by
    change Term.app .mul (fun j=>substTerm args (Fin.cases (.var 0) (fun _=>.var 1) j)) = Term.app .mul args
    congr; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := by apply Fin.ext; omega
      subst j; rfl
  have h' : Derives [] (.imp (.and (.le a C1) (.le b C1)) (.le (mulT a b) C1)) := by
    simpa only [List.map_nil,mulClosure,subst,subst_const_one,hm,substTerm,h0,h1] using h
  exact Derives.impE (Derives.weak (by simp) h') (Derives.andI ha hb)

theorem compose_bound_ctx {n : Nat} {Γ : List (Form n)} (t : Term n) (h : Derives Γ (.le t C1)) :
    Derives Γ (.le (.app (.compose t) (vars n)) C1) := by
  exact replace_le_left (eq_symm_object (Derives.ax (Ax.term t))) h

theorem proof_step_guard (cl : Derives [] mulClosure) :
    Derives [] (.imp (.le (.var 0) C1) (.le (.app proofStep (vars 7)) C1)) := by
  apply Derives.impI
  rw [exact_proof_step]
  apply compose_bound_ctx
  exact mul_bound_from cl _ _ (Derives.hyp (by simp))
    (mul_bound_from cl _ _ (Derives.weak (by simp) proof_factor1_bound) (Derives.weak (by simp) proof_factor2_bound))

theorem goal_step_guard (cl : Derives [] mulClosure) :
    Derives [] (.imp (.le (.var 0) C1) (.le (.app goalStep (vars 6)) C1)) := by
  apply Derives.impI
  rw [exact_goal_step]
  apply compose_bound_ctx
  exact mul_bound_from cl _ _ (Derives.hyp (by simp))
    (mul_bound_from cl _ _ (Derives.weak (by simp) goal_factor1_bound) (Derives.weak (by simp) goal_factor2_bound))

theorem base_step_guard (cl : Derives [] mulClosure) :
    Derives [] (.imp (.le (.var 0) C1) (.le (.app baseStep (vars 5)) C1)) := by
  apply Derives.impI
  unfold baseStep
  apply compose_bound_ctx
  exact mul_bound_from cl _ _ (Derives.hyp (by simp)) (Derives.weak (by simp) (zero_bound _))

-- The constant bound symbol equals the numeral via actual composition axiom.
theorem one_bound_term {r : Nat} (u : Term (r+1)) :
    Derives [] (.eq (appY (.compose C1) u) C1) := by
  have h : Derives [] (embedOpen (termAxiom (C1 : Term (r+1)))) :=
    Derives.ax (Ax.term C1)
  have hs := Derives.sub (Fin.cases u (xVars r)) h
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,subst_const_one,appY] using hs

def scanC {r : Nat} (h : Code (r+2)) : Code (r+1) := .notation (.compose C1) h h (.compose C1)

-- Instantiate the already derived actual step guard at the actual prior
-- scan value and current prefix; the prior scan is unconditionally bounded.
theorem scan_guard_at {r : Nat} (h : Code (r+2))
    (stepGuard : Derives [] (.imp (.le (.var 0) C1) (.le (.app h (vars (r+2))) C1))) :
    Derives [] (.le (appStep h (appY (scanC h) (.var 0)) (.var 0)) C1) := by
  let args : Sub (r+2) (r+1) := Fin.cases (appY (scanC h) (.var 0)) (Fin.cases (.var 0) (xVars r))
  have hs := Derives.sub args stepGuard
  have hs' : Derives [] (.imp (.le (appY (scanC h) (.var 0)) C1)
      (.le (appStep h (appY (scanC h) (.var 0)) (.var 0)) C1)) := by
    simpa only [List.map_nil,subst,substTerm,subst_app_vars,subst_const_one,args,appStep] using hs
  have hb : Derives [] (.le (appY (scanC h) (.var 0)) C1) :=
    const_one_bound_apply (.compose C1) h h (Fin.cases (.var 0) (xVars r))
  exact Derives.impE hs' hb

-- Actual ordinary object proof of the complete guarded digit recurrence
-- after the single arithmetic closure lemma is supplied. The even guard
-- remains exactly y≠0, required by notation; odd has no premise.
theorem scan_even_rec {r : Nat} (h : Code (r+2))
    (stepGuard : Derives [] (.imp (.le (.var 0) C1) (.le (.app h (vars (r+2))) C1))) :
    Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY (scanC h) (mul two (.var 0))) (appStep h (appY (scanC h) (.var 0)) (.var 0)))) := by
  let f := scanC h
  let b : Code (r+1) := .compose C1
  have hg : Derives [] (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (mul two (.var 0)))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) (scan_guard_at h stepGuard)
  have ha : Derives [] (embedOpen (.imp
      (.and (.not (.eq (.var 0) z)) (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (mul two (.var 0)))))
      (.eq (appY f (mul two (.var 0))) (appStep h (appY f (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C1) h h b _ (by simp [notationAxioms,scanC,f,b,yVar])
  apply Derives.impI
  exact Derives.impE (Derives.weak (by simp) ha) (Derives.andI (Derives.hyp (by simp [embedOpen])) (Derives.weak (by simp) hg))

theorem scan_odd_rec {r : Nat} (h : Code (r+2))
    (stepGuard : Derives [] (.imp (.le (.var 0) C1) (.le (.app h (vars (r+2))) C1))) :
    Derives [] (.eq (appY (scanC h) (succ (mul two (.var 0)))) (appStep h (appY (scanC h) (.var 0)) (.var 0))) := by
  let f := scanC h
  let b : Code (r+1) := .compose C1
  have hg : Derives [] (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0))))) :=
    replace_le_right (eq_symm_object (one_bound_term _)) (scan_guard_at h stepGuard)
  have ha : Derives [] (embedOpen (.imp
      (.le (appStep h (appY f (.var 0)) (.var 0)) (appY b (succ (mul two (.var 0)))))
      (.eq (appY f (succ (mul two (.var 0)))) (appStep h (appY f (.var 0)) (.var 0))))) := by
    apply Derives.ax
    exact Ax.notation (.compose C1) h h b _ (by simp [notationAxioms,scanC,f,b,yVar])
  exact Derives.impE ha hg

-- Concrete historical proofScan recurrence, no target-independent name.
theorem proof_scan_even (cl : Derives [] mulClosure) :
    Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY proofScan (mul two (.var 0))) (appStep proofStep (appY proofScan (.var 0)) (.var 0)))) :=
    scan_even_rec proofStep (proof_step_guard cl)
theorem proof_scan_odd (cl : Derives [] mulClosure) :
    Derives [] (.eq (appY proofScan (succ (mul two (.var 0)))) (appStep proofStep (appY proofScan (.var 0)) (.var 0))) :=
    scan_odd_rec proofStep (proof_step_guard cl)
theorem goal_scan_even (cl : Derives [] mulClosure) :
    Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY goalScan (mul two (.var 0))) (appStep goalStep (appY goalScan (.var 0)) (.var 0)))) :=
    scan_even_rec goalStep (goal_step_guard cl)
theorem goal_scan_odd (cl : Derives [] mulClosure) :
    Derives [] (.eq (appY goalScan (succ (mul two (.var 0)))) (appStep goalStep (appY goalScan (.var 0)) (.var 0))) :=
    scan_odd_rec goalStep (goal_step_guard cl)
theorem base_scan_even (cl : Derives [] mulClosure) :
    Derives [] (.imp (.not (.eq (.var 0) z))
      (.eq (appY baseScan (mul two (.var 0))) (appStep baseStep (appY baseScan (.var 0)) (.var 0)))) :=
    scan_even_rec baseStep (base_step_guard cl)
theorem base_scan_odd (cl : Derives [] mulClosure) :
    Derives [] (.eq (appY baseScan (succ (mul two (.var 0)))) (appStep baseStep (appY baseScan (.var 0)) (.var 0))) :=
    scan_odd_rec baseStep (base_step_guard cl)

-- Exact concrete PIND formulas: query index itself is a paid word v, not
-- a potentially enormous numerical loop bound. Its bit-length indexes a row.
-- Proof arguments [scanPrefix,queryPrefix,w,base,bc,rows,cap].
def proofScanAt : Term 7 := .app proofScan (Fin.cases (.var 0) (fun j=>.var j.succ.succ))
def proofLocalAt : Term 7 × Term 7 :=
  let s : Sub 7 7 := Fin.cases C0 (fun j=>.var j.succ)
  (substTerm s proofFactors.1,substTerm s proofFactors.2)
def proofInvariant : OpenFormula 7 := .imp
  (.and (.eq proofScanAt C1) (.eq (lessT (lenT (.var 1)) (lenT (.var 0))) C1))
  (.and (.eq proofLocalAt.1 C1) (.eq proofLocalAt.2 C1))

-- Goal arguments [scanPrefix,queryPrefix,w,rows,lc,gs].
def goalScanAt : Term 6 := .app goalScan (Fin.cases (.var 0) (fun j=>.var j.succ.succ))
def goalLocalAt : Term 6 × Term 6 :=
  let s : Sub 6 6 := Fin.cases C0 (fun j=>.var j.succ)
  (substTerm s goalFactors.1,substTerm s goalFactors.2)
def goalInvariant : OpenFormula 6 := .imp
  (.and (.eq goalScanAt C1) (.eq (lessT (lenT (.var 1)) (lenT (.var 0))) C1))
  (.and (.eq goalLocalAt.1 C1) (.eq goalLocalAt.2 C1))

theorem proof_prefix_induction
    (h0 : Derives [] (pindBase proofInvariant))
    (hs : Derives [] (.all (.imp (pindParent proofInvariant) (embedOpen proofInvariant)))) :
    Derives [] (.all (embedOpen proofInvariant)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction proofInvariant)) h0) hs

theorem goal_prefix_induction
    (h0 : Derives [] (pindBase goalInvariant))
    (hs : Derives [] (.all (.imp (pindParent goalInvariant) (embedOpen goalInvariant)))) :
    Derives [] (.all (embedOpen goalInvariant)) :=
  Derives.impE (Derives.impE (Derives.ax (Ax.induction goalInvariant)) h0) hs

theorem proof_prefix_instantiate (u : Term 6)
    (h0 : Derives [] (pindBase proofInvariant))
    (hs : Derives [] (.all (.imp (pindParent proofInvariant) (embedOpen proofInvariant)))) :
    Derives [] (instanceOf (embedOpen proofInvariant) u) :=
  Derives.allE u (proof_prefix_induction h0 hs)

theorem goal_prefix_instantiate (u : Term 5)
    (h0 : Derives [] (pindBase goalInvariant))
    (hs : Derives [] (.all (.imp (pindParent goalInvariant) (embedOpen goalInvariant)))) :
    Derives [] (instanceOf (embedOpen goalInvariant) u) :=
  Derives.allE u (goal_prefix_induction h0 hs)

-- Small ordinary arithmetic numeral proofs needed by zero/digit bases.
theorem subst_const_zero {n m : Nat} (s : Sub n m) : substTerm s (C0 : Term n) = (C0 : Term m) := by
  unfold C0; simp only [substTerm]; congr; funext j; exact Fin.elim0 j

theorem zero_le_term {n : Nat} (a : Term n) : Derives [] (.le C0 a) := by
  have h : Derives [] (embedOpen (.le z x)) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  change Derives [] (.le (C0:Term 2) x) at h
  have hs := Derives.sub (fun _=>a) h
  simpa only [List.map_nil,subst,subst_const_zero,substTerm,x] using hs

theorem numeral_order_10 : Derives [] (.and
    (.imp (.le (C1:Term 0) C0) (.and (.le C0 C0) (.not (.eq C0 C0))))
    (.imp (.and (.le C0 C0) (.not (.eq C0 C0))) (.le C1 C0))) := by
  have h : Derives [] (embedOpen (iffF (.le (succ y) x) (.and (.le y x) (.not (.eq y x))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hs := Derives.sub (fun _=> (C0:Term 0)) h
  simpa only [List.map_nil,embedOpen,iffF,subst,substTerm,x,y,succ,z] using hs

theorem numeral_order_11 : Derives [] (.and
    (.imp (.le (C1:Term 0) C1) (.and (.le C0 C1) (.not (.eq C0 C1))))
    (.imp (.and (.le C0 C1) (.not (.eq C0 C1))) (.le C1 C1))) := by
  have h : Derives [] (embedOpen (iffF (.le (succ y) x) (.and (.le y x) (.not (.eq y x))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  let args : Sub 2 0 := Fin.cases C1 (fun _=>C0)
  have h0 : args 0 = C1 := rfl
  have h1 : args 1 = C0 := rfl
  have hs := Derives.sub args h
  simpa only [List.map_nil,embedOpen,iffF,subst,substTerm,x,y,succ,z,h0,h1] using hs

theorem zero_ne_one_object : Derives [] (.not (.eq (C0:Term 0) C1)) := by
  apply Derives.notI
  have he : Derives [.eq (C0:Term 0) C1] (.eq C0 C1) := Derives.hyp (by simp)
  have hz : Derives [.eq (C0:Term 0) C1] (.le C0 C0) := Derives.weak (by simp) (zero_le_term C0)
  have h10 := replace_le_left he hz
  have h := Derives.impE (Derives.andL (Derives.weak (by simp) numeral_order_10)) h10
  exact Derives.notE (Derives.andR h) (Derives.eqRefl C0)

theorem one_le_one_object : Derives [] (.le (C1:Term 0) C1) :=
  Derives.impE (Derives.andR numeral_order_11) (Derives.andI (zero_le_term C1) zero_ne_one_object)

theorem one_le_one_any (n : Nat) : Derives [] (.le (C1:Term n) C1) := by
  have h := Derives.sub (Fin.elim0 : Sub 0 n) one_le_one_object
  simpa only [List.map_nil,subst,subst_const_one] using h

theorem one_base_term {r : Nat} : Derives [] (.eq (appBase (.compose C1 : Code r)) C1) := by
  have h : Derives [] (embedOpen (termAxiom (C1 : Term r))) := Derives.ax (Ax.term C1)
  have hs := Derives.sub (xVars r) h
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,subst_const_one,appBase] using hs

-- All actual proof/goal/base scan ZERO equations now have full unconditional
-- checked object proofs, including the formerly guarded base bound.
theorem scan_zero_rec {r : Nat} (h : Code (r+2)) :
    Derives [] (.eq (appY (scanC h) z) C1) := by
  let g : Code r := .compose C1
  let b : Code (r+1) := .compose C1
  let f := scanC h
  have he : Derives [] (.eq (appBase g) C1) := one_base_term
  have hb : Derives [] (.eq (appY b z) C1) := one_bound_term z
  have hg : Derives [] (.le (appBase g) (appY b z)) :=
    replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object he) (one_le_one_any _))
  have ha : Derives [] (embedOpen (.imp (.le (appBase g) (appY b z)) (.eq (appY f z) (appBase g)))) := by
    apply Derives.ax
    exact Ax.notation g h h b _ (by simp [notationAxioms,scanC,f,b,g,yVar])
  have hrec := Derives.impE ha hg
  let p : Form (r+2) := .eq (weaken (appY f z)) (.var 0)
  have hpa : instanceOf p (appBase g) = .eq (appY f z) (appBase g) := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  have hpb : instanceOf p C1 = .eq (appY f z) C1 := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  change Derives [] (.eq (appY f z) C1)
  rw [←hpb]
  apply Derives.eqReplace p (appBase g) C1 he
  rwa [hpa]

theorem proof_scan_zero : Derives [] (.eq (appY proofScan z) C1) := scan_zero_rec proofStep
theorem goal_scan_zero : Derives [] (.eq (appY goalScan z) C1) := scan_zero_rec goalStep
theorem base_scan_zero : Derives [] (.eq (appY baseScan z) C1) := scan_zero_rec baseStep

#print axioms one_le_one_any
#print axioms one_base_term
#print axioms scan_zero_rec
#print axioms proof_scan_zero
#print axioms goal_scan_zero
#print axioms base_scan_zero
#print axioms zero_le_term
#print axioms numeral_order_10
#print axioms numeral_order_11
#print axioms zero_ne_one_object
#print axioms one_le_one_object
#print axioms proof_prefix_induction
#print axioms goal_prefix_induction
#print axioms proof_prefix_instantiate
#print axioms goal_prefix_instantiate
#print axioms one_bound_term
#print axioms scan_guard_at
#print axioms scan_even_rec
#print axioms scan_odd_rec
#print axioms proof_scan_even
#print axioms proof_scan_odd
#print axioms goal_scan_even
#print axioms goal_scan_odd
#print axioms base_scan_even
#print axioms base_scan_odd
#print axioms mul_bound_from
#print axioms proof_step_guard
#print axioms goal_step_guard
#print axioms base_step_guard
#print axioms eq_symm_object
#print axioms replace_le_left
#print axioms compose_bound
#print axioms eq_code_bound
#print axioms less_code_bound
#print axioms eq_bound
#print axioms less_bound
#print axioms exact_proof_step
#print axioms proof_factor1_bound
#print axioms proof_factor2_bound
#print axioms exact_goal_step
#print axioms goal_factor1_bound
#print axioms goal_factor2_bound
#print axioms subst_weaken_term
#print axioms replace_le_right
#print axioms const_one_bound
#print axioms const_one_bound_apply
#print axioms bit_bound
#print axioms zero_bound
#print axioms neg_bound
#print axioms xor_bound
#print axioms or_bound
#print axioms eq_bit_bound
#print axioms proof_scan_bound
#print axioms base_scan_bound
#print axioms goal_scan_bound
end
end D2042
