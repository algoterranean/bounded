import ScanObject
namespace D2050
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042
noncomputable section

-- Equality on terms in genuine object natural deduction.
theorem eq_trans_obj {n : Nat} {Γ : List (Form n)} {a b c : Term n}
    (h : Derives Γ (.eq a b)) (k : Derives Γ (.eq b c)) : Derives Γ (.eq a c) := by
  let p : Form (n+1) := .eq (weaken a) (.var 0)
  have hp : instanceOf p b = .eq a b := by unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  have hq : instanceOf p c = .eq a c := by unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  rw [←hq]
  apply Derives.eqReplace p b c k
  rwa [hp]

def boolForm {n : Nat} (a : Term n) : Form n := .or (.eq a C0) (.eq a C1)

theorem mulT_eq {n : Nat} (a b : Term n) : mulT a b = mul a b := by
  unfold mulT binary mul
  congr; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    have he : i=0 := by apply Fin.ext; omega
    subst i; rfl

theorem addT_eq {n : Nat} (a b : Term n) : addT a b = add a b := by
  unfold addT binary add
  congr; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    have he : i=0 := by apply Fin.ext; omega
    subst i; rfl

theorem subst_binary {n m : Nat} (s : Sub n m) (f : Code 2) (a b : Term n) :
    substTerm s (binary f a b) = binary f (substTerm s a) (substTerm s b) := by
  unfold binary
  change Term.app f _ = Term.app f _
  congr; funext j
  cases j using Fin.cases <;> rfl

theorem subst_succT {n m : Nat} (s : Sub n m) (a : Term n) :
    substTerm s (succT a) = succT (substTerm s a) := rfl

-- Actual product-zero and additive-zero base equations.
theorem mul_zero_obj {n : Nat} (a : Term n) : Derives [] (.eq (mulT a C0) C0) := by
  have h : Derives [] (embedOpen (.eq (mul x z) z)) := Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (mulT x C0) C0) := by rw [mulT_eq]; exact h
  have hs := Derives.sub (fun _=>a) hh
  simpa only [List.map_nil,subst,mulT,subst_binary,subst_const_zero,substTerm,x] using hs

theorem add_zero_obj {n : Nat} (a : Term n) : Derives [] (.eq (addT a C0) a) := by
  have h : Derives [] (embedOpen (.eq (add x z) x)) := Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (addT x C0) x) := by rw [addT_eq]; exact h
  have hs := Derives.sub (fun _=>a) hh
  simpa only [List.map_nil,subst,addT,subst_binary,subst_const_zero,substTerm,x] using hs

-- Exact closed numeral arithmetic, with base axioms instantiated at actual
-- ground terms, then equality elimination and transitivity.
theorem add_01_obj : Derives [] (.eq (addT (C0:Term 0) C1) C1) := by
  have h : Derives [] (embedOpen (.eq (add x (succ y)) (succ (add x y)))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (addT x (succT y)) (succT (addT x y))) := by
    rw [addT_eq,addT_eq]; exact h
  have hs := Derives.sub (fun _=>(C0 : Term 0)) hh
  have h' : Derives [] (.eq (addT (C0:Term 0) C1) (succT (addT C0 C0))) := by
    simpa only [List.map_nil,subst,addT,subst_binary,subst_succT,substTerm,x,y] using hs
  let p : Form 1 := .eq (weaken (succT (addT (C0:Term 0) C0))) (succT (.var 0))
  have he : Derives [] (.eq (succT (addT (C0:Term 0) C0)) C1) := by
    have hp : instanceOf p (addT C0 C0) = .eq (succT (addT C0 C0)) (succT (addT C0 C0)) := by
      unfold p instanceOf subst; rw [subst_weaken_term]; rfl
    have hq : instanceOf p C0 = .eq (succT (addT C0 C0)) C1 := by
      unfold p instanceOf subst; rw [subst_weaken_term]; rfl
    rw [←hq]
    apply Derives.eqReplace p (addT C0 C0) C0 (add_zero_obj C0)
    rw [hp]; exact Derives.eqRefl _
  exact eq_trans_obj h' he

-- General binary congruence in the actual object proof calculus.
theorem binary_congr_left {n : Nat} {Γ : List (Form n)} (f : Code 2) (a b c : Term n)
    (h : Derives Γ (.eq a b)) : Derives Γ (.eq (binary f a c) (binary f b c)) := by
  let p : Form (n+1) := .eq (weaken (binary f a c)) (binary f (.var 0) (weaken c))
  have hp : instanceOf p a = .eq (binary f a c) (binary f a c) := by
    unfold p instanceOf subst; rw [subst_weaken_term,subst_binary,subst_weaken_term]; rfl
  have hq : instanceOf p b = .eq (binary f a c) (binary f b c) := by
    unfold p instanceOf subst; rw [subst_weaken_term,subst_binary,subst_weaken_term]; rfl
  rw [←hq]
  apply Derives.eqReplace p a b h
  rw [hp]; exact Derives.eqRefl _

theorem binary_congr_right {n : Nat} {Γ : List (Form n)} (f : Code 2) (a b c : Term n)
    (h : Derives Γ (.eq b c)) : Derives Γ (.eq (binary f a b) (binary f a c)) := by
  let p : Form (n+1) := .eq (weaken (binary f a b)) (binary f (weaken a) (.var 0))
  have hp : instanceOf p b = .eq (binary f a b) (binary f a b) := by
    unfold p instanceOf subst; rw [subst_weaken_term,subst_binary,subst_weaken_term]; rfl
  have hq : instanceOf p c = .eq (binary f a b) (binary f a c) := by
    unfold p instanceOf subst; rw [subst_weaken_term,subst_binary,subst_weaken_term]; rfl
  rw [←hq]
  apply Derives.eqReplace p b c h
  rw [hp]; exact Derives.eqRefl _

theorem mul_succ_obj {n : Nat} (a b : Term n) :
    Derives [] (.eq (mulT a (succT b)) (addT (mulT a b) a)) := by
  have h : Derives [] (embedOpen (.eq (mul x (succ y)) (add (mul x y) x))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (mulT x (succT y)) (addT (mulT x y) x)) := by
    rw [mulT_eq,addT_eq,mulT_eq]; exact h
  let s : Sub 2 n := Fin.cases a (fun _=>b)
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have hs := Derives.sub s hh
  simpa only [List.map_nil,subst,mulT,addT,subst_binary,subst_succT,substTerm,x,y,h0,h1] using hs

theorem mul_01_obj : Derives [] (.eq (mulT (C0:Term 0) C1) C0) := by
  have h := mul_succ_obj (C0:Term 0) C0
  exact eq_trans_obj h (eq_trans_obj (binary_congr_left .add _ _ _ (mul_zero_obj C0)) (add_zero_obj C0))

theorem mul_11_obj : Derives [] (.eq (mulT (C1:Term 0) C1) C1) := by
  have h := mul_succ_obj (C1:Term 0) C0
  exact eq_trans_obj h (eq_trans_obj (binary_congr_left .add _ _ _ (mul_zero_obj C1)) add_01_obj)

theorem ground_mul_bits {n : Nat} (a b : Bool) : Derives []
    (.eq (mulT (if a then C1 else C0) (if b then C1 else C0)) (if a && b then C1 else C0 : Term n)) := by
  cases b with
  | false => cases a <;> exact mul_zero_obj _
  | true =>
    cases a
    · have h := Derives.sub (Fin.elim0 : Sub 0 n) mul_01_obj
      simpa only [List.map_nil,subst,mulT,subst_binary,subst_const_one,subst_const_zero] using h
    · have h := Derives.sub (Fin.elim0 : Sub 0 n) mul_11_obj
      simpa only [List.map_nil,subst,mulT,subst_binary,subst_const_one,subst_const_zero] using h

theorem bool_mul_branch {n : Nat} {Γ : List (Form n)} (a b : Term n) (u v : Bool)
    (ha : Derives Γ (.eq a (if u then C1 else C0)))
    (hb : Derives Γ (.eq b (if v then C1 else C0))) : Derives Γ (boolForm (mulT a b)) := by
  have he := eq_trans_obj (binary_congr_left .mul a _ b ha) (binary_congr_right .mul _ b _ hb)
  have h := eq_trans_obj he (Derives.weak (by simp) (ground_mul_bits u v))
  by_cases huv : u && v
  · apply Derives.orR; simpa only [huv,if_true] using h
  · apply Derives.orL; simpa only [huv,if_false] using h

theorem bool_mul_obj {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (ha : Derives Γ (boolForm a)) (hb : Derives Γ (boolForm b)) : Derives Γ (boolForm (mulT a b)) := by
  apply Derives.orE ha
  · apply Derives.orE (Derives.weak (by intro q hq; simp [hq]) hb)
    · exact bool_mul_branch a b false false (Derives.hyp (by simp)) (Derives.hyp (by simp))
    · exact bool_mul_branch a b false true (Derives.hyp (by simp)) (Derives.hyp (by simp))
  · apply Derives.orE (Derives.weak (by intro q hq; simp [hq]) hb)
    · exact bool_mul_branch a b true false (Derives.hyp (by simp)) (Derives.hyp (by simp))
    · exact bool_mul_branch a b true true (Derives.hyp (by simp)) (Derives.hyp (by simp))

theorem bool_to_bound {n : Nat} {Γ : List (Form n)} (a : Term n)
    (ha : Derives Γ (boolForm a)) : Derives Γ (.le a C1) := by
  apply Derives.orE ha
  · exact replace_le_left (eq_symm_object (Derives.hyp (by simp)))
      (Derives.weak (by simp) (zero_le_term C1))
  · exact replace_le_left (eq_symm_object (Derives.hyp (by simp)))
      (Derives.weak (by simp) (one_le_one_any n))

-- Actual base order axiom specialized to arbitrary terms.
theorem succ_order_obj {n : Nat} (a b : Term n) : Derives [] (.and
    (.imp (.le (succT a) b) (.and (.le a b) (.not (.eq a b))))
    (.imp (.and (.le a b) (.not (.eq a b))) (.le (succT a) b))) := by
  have h : Derives [] (embedOpen (iffF (.le (succ y) x) (.and (.le y x) (.not (.eq y x))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  let s : Sub 2 n := Fin.cases b (fun _=>a)
  have h0 : s 0=b := rfl
  have h1 : s 1=a := rfl
  have hs := Derives.sub s h
  have h' : substTerm s (succ y) = succT a := by rfl
  simpa only [List.map_nil,embedOpen,iffF,subst,h',substTerm,x,y,h0,h1] using hs

-- Remaining exact generic ORDER proof obligation (not axiom).
def orderTrans : Form 3 := .imp (.and (.le (.var 0) (.var 1)) (.le (.var 1) (.var 2))) (.le (.var 0) (.var 2))

theorem trans_apply {n : Nat} {Γ : List (Form n)} (tr : Derives [] orderTrans)
    (a b c : Term n) (ha : Derives Γ (.le a b)) (hb : Derives Γ (.le b c)) : Derives Γ (.le a c) := by
  let s : Sub 3 n := Fin.cases a (Fin.cases b (fun _=>c))
  have h0 : s 0=a := rfl
  have h1 : s 1=b := rfl
  have h2 : s 2=c := rfl
  have hs := Derives.sub s tr
  have h : Derives [] (.imp (.and (.le a b) (.le b c)) (.le a c)) := by
    simpa only [List.map_nil,orderTrans,subst,substTerm,h0,h1,h2] using hs
  exact Derives.impE (Derives.weak (by simp) h) (Derives.andI ha hb)

-- In the actual historical calculus, the previous mulClosure gap reduces
-- entirely to ordinary order transitivity (an explicit checked proof needed).
theorem bounded_to_bool {n : Nat} {Γ : List (Form n)} (tr : Derives [] orderTrans)
    (a : Term n) (ha : Derives Γ (.le a C1)) : Derives Γ (boolForm a) := by
  apply Derives.dne
  apply Derives.notI
  let G := (.not (boolForm a))::Γ
  have hn : Derives G (.not (boolForm a)) := Derives.hyp (by simp [G])
  have hz : Derives G (.not (.eq C0 a)) := by
    apply Derives.notI
    have he : Derives (.eq C0 a::G) (.eq C0 a) := Derives.hyp (by simp)
    apply Derives.notE (Derives.weak (by intro q hq; simp [hq]) hn)
    exact Derives.orL (eq_symm_object he)
  have h1 : Derives G (.not (.eq C1 a)) := by
    apply Derives.notI
    have he : Derives (.eq C1 a::G) (.eq C1 a) := Derives.hyp (by simp)
    apply Derives.notE (Derives.weak (by intro q hq; simp [hq]) hn)
    exact Derives.orR (eq_symm_object he)
  have h01 : Derives G (.le C0 a) := Derives.weak (by simp) (zero_le_term a)
  have h11 : Derives G (.le C1 a) :=
    Derives.impE (Derives.andR (Derives.weak (by simp) (succ_order_obj C0 a))) (Derives.andI h01 hz)
  have h21 : Derives G (.le C2 a) :=
    Derives.impE (Derives.andR (Derives.weak (by simp) (succ_order_obj C1 a))) (Derives.andI h11 h1)
  have h21' : Derives G (.le C2 C1) := trans_apply tr _ _ _ h21 (Derives.weak (by intro q hq; simp [G,hq]) ha)
  have hn11 := Derives.andR (Derives.impE (Derives.andL (Derives.weak (by simp) (succ_order_obj (C1:Term n) C1))) h21')
  exact Derives.notE hn11 (Derives.eqRefl C1)

theorem mulClosure_from_trans (tr : Derives [] orderTrans) : Derives [] mulClosure := by
  apply Derives.impI
  have hp : Derives [.and (.le (.var 0 : Term 2) C1) (.le (.var 1) C1)]
      (.and (.le (.var 0) C1) (.le (.var 1) C1)) := Derives.hyp (by simp)
  exact bool_to_bound _ (bool_mul_obj _ _ (bounded_to_bool tr _ (Derives.andL hp)) (bounded_to_bool tr _ (Derives.andR hp)))

-- Constant numeral composition instantiated at arbitrary actual arguments.
def cv {n : Nat} (b : Bool) : Term n := if b then C1 else C0

theorem subst_cv {n m : Nat} (s : Sub n m) (b : Bool) : substTerm s (cv b) = cv b := by
  cases b <;> simp only [cv,if_true,if_false,subst_const_zero,subst_const_one,Bool.false_eq_true]

theorem compose_const_obj {n r : Nat} (b : Bool) (args : Fin r→Term n) :
    Derives [] (.eq (.app (.compose (cv b : Term r)) args) (cv b)) := by
  have h : Derives [] (embedOpen (termAxiom (cv b : Term r))) := Derives.ax (Ax.term _)
  have hs := Derives.sub args h
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,subst_cv] using hs

theorem cv_le_one (n : Nat) (b : Bool) : Derives [] (.le (cv b : Term n) C1) := by
  cases b
  · exact zero_le_term C1
  · exact one_le_one_any n

def constDigit (g : Code 0) (b0 b1 : Bool) : Code 1 :=
    .notation g (.compose (cv b0)) (.compose (cv b1)) (.compose C1)

-- Constant output bound guards all discharged with actual numeral proofs.
theorem const_digit_even (g : Code 0) (b0 b1 : Bool) :
    Derives [] (.imp (.not (.eq (.var 0) z)) (.eq (appY (constDigit g b0 b1) (mul two (.var 0))) (cv b0))) := by
  let f := constDigit g b0 b1
  let h0 : Code 2 := .compose (cv b0)
  let h1 : Code 2 := .compose (cv b1)
  let bd : Code 1 := .compose C1
  let u : Term 1 := .var 0
  have hc : Derives [] (.eq (appStep h0 (appY f u) u) (cv b0)) := compose_const_obj b0 _
  have hb : Derives [] (.eq (appY bd (mul two u)) C1) := one_bound_term _
  have hg : Derives [] (.le (appStep h0 (appY f u) u) (appY bd (mul two u))) :=
    replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object hc) (cv_le_one 1 b0))
  have ha : Derives [] (embedOpen (.imp
      (.and (.not (.eq u z)) (.le (appStep h0 (appY f u) u) (appY bd (mul two u))))
      (.eq (appY f (mul two u)) (appStep h0 (appY f u) u)))) := by
    apply Derives.ax
    exact Ax.notation g h0 h1 bd _ (by simp [notationAxioms,constDigit,f,h0,h1,bd,u,yVar])
  apply Derives.impI
  have hv : Derives [.not (.eq (.var 0) z)] (.eq (appY f (mul two u)) (appStep h0 (appY f u) u)) :=
    Derives.impE (Derives.weak (by simp) ha)
      (Derives.andI (Derives.hyp (by simp [embedOpen,u])) (Derives.weak (by simp) hg))
  exact eq_trans_obj hv (Derives.weak (by simp) hc)

theorem const_digit_odd (g : Code 0) (b0 b1 : Bool) :
    Derives [] (.eq (appY (constDigit g b0 b1) (succ (mul two (.var 0)))) (cv b1)) := by
  let f := constDigit g b0 b1
  let h0 : Code 2 := .compose (cv b0)
  let h1 : Code 2 := .compose (cv b1)
  let bd : Code 1 := .compose C1
  let u : Term 1 := .var 0
  have hc : Derives [] (.eq (appStep h1 (appY f u) u) (cv b1)) := compose_const_obj b1 _
  have hb : Derives [] (.eq (appY bd (succ (mul two u))) C1) := one_bound_term _
  have hg : Derives [] (.le (appStep h1 (appY f u) u) (appY bd (succ (mul two u)))) :=
    replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object hc) (cv_le_one 1 b1))
  have ha : Derives [] (embedOpen (.imp
      (.le (appStep h1 (appY f u) u) (appY bd (succ (mul two u))))
      (.eq (appY f (succ (mul two u))) (appStep h1 (appY f u) u)))) := by
    apply Derives.ax
    exact Ax.notation g h0 h1 bd _ (by simp [notationAxioms,constDigit,f,h0,h1,bd,u,yVar])
  exact eq_trans_obj (Derives.impE ha hg) hc

theorem const_digit_zero (g : Code 0) (b0 b1 b : Bool)
    (hc : Derives [] (.eq (appBase g) (cv b : Term 1))) :
    Derives [] (.eq (appY (constDigit g b0 b1) z) (cv b)) := by
  let f := constDigit g b0 b1
  let h0 : Code 2 := .compose (cv b0)
  let h1 : Code 2 := .compose (cv b1)
  let bd : Code 1 := .compose C1
  have hb : Derives [] (.eq (appY bd z) C1) := one_bound_term _
  have hg : Derives [] (.le (appBase g) (appY bd z)) :=
    replace_le_right (eq_symm_object hb) (replace_le_left (eq_symm_object hc) (cv_le_one 1 b))
  have ha : Derives [] (embedOpen (.imp (.le (appBase g) (appY bd z)) (.eq (appY f z) (appBase g)))) := by
    apply Derives.ax
    exact Ax.notation g h0 h1 bd _ (by simp [notationAxioms,constDigit,f,h0,h1,bd,yVar])
  exact eq_trans_obj (Derives.impE ha hg) hc

theorem bit_zero_obj : Derives [] (.eq (appY bit0Code z) C0) := by
  apply const_digit_zero .zero false true false
  have h : appBase (.zero : Code 0) = (C0 : Term 1) := by
    unfold appBase C0; congr; funext j; exact Fin.elim0 j
  rw [h]; exact Derives.eqRefl _

theorem zero_zero_obj : Derives [] (.eq (appY zcheckCode z) C1) :=
  const_digit_zero (.compose C1) false false true (compose_const_obj true _)

-- Actual G2036 bit and zero test code equations, not another Boolean clone.
theorem bit_even_obj : Derives [] (.imp (.not (.eq (.var 0) z))
    (.eq (appY bit0Code (mul two (.var 0))) C0)) := const_digit_even .zero false true
theorem bit_odd_obj : Derives [] (.eq (appY bit0Code (succ (mul two (.var 0)))) C1) := const_digit_odd .zero false true
theorem zero_even_obj : Derives [] (.imp (.not (.eq (.var 0) z))
    (.eq (appY zcheckCode (mul two (.var 0))) C0)) := const_digit_even (.compose C1) false false
theorem zero_odd_obj : Derives [] (.eq (appY zcheckCode (succ (mul two (.var 0)))) C0) := const_digit_odd (.compose C1) false false

-- Historical msp constructor equals G2036 binary form, by finite tuple extensionality.
theorem msT_eq {n : Nat} (a b : Term n) : mspT a b = ms a b := by
  unfold mspT binary ms
  congr; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    have he : i=0 := by apply Fin.ext; omega
    subst i; rfl

theorem msp_zero_obj {n : Nat} (a : Term n) : Derives [] (.eq (mspT a C0) a) := by
  have h : Derives [] (embedOpen (.eq (ms x z) x)) := Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.eq (mspT x C0) x) := by rw [msT_eq]; exact h
  have hs := Derives.sub (fun _=>a) hh
  simpa only [List.map_nil,subst,mspT,subst_binary,subst_const_zero,substTerm,x] using hs

-- Real binary decomposition from basic12 parity clause and msp-zero.
theorem parity_obj {n : Nat} (a : Term n) : Derives [] (.or
    (.eq a (mulT C2 (mspT a C1))) (.eq a (succT (mulT C2 (mspT a C1))))) := by
  have h : Derives [] (embedOpen (.or (.eq (ms x y) (mul two (ms x (succ y))))
      (.eq (ms x y) (succ (mul two (ms x (succ y))))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have hh : Derives [] (.or (.eq (mspT x y) (mulT C2 (mspT x (succT y))))
      (.eq (mspT x y) (succT (mulT C2 (mspT x (succT y)))))) := by
    simp only [msT_eq,mulT_eq]; exact h
  let args : Sub 2 n := Fin.cases a (fun _=>C0)
  have h0 : args 0=a := rfl
  have h1 : args 1=C0 := rfl
  have h2 : substTerm args (C2:Term 2) = (C2:Term n) := by
    change substTerm args (succT C1) = _
    rw [subst_succT,subst_const_one];rfl
  have hs := Derives.sub args hh
  have hh' : Derives [] (.or (.eq (mspT a C0) (mulT C2 (mspT a C1)))
      (.eq (mspT a C0) (succT (mulT C2 (mspT a C1))))) := by
    simpa only [List.map_nil,subst,subst_succT,mulT,mspT,subst_binary,h2,substTerm,x,y,h0,h1] using hs
  apply Derives.orE hh'
  · apply Derives.orL
    exact eq_trans_obj (eq_symm_object (Derives.weak (by simp) (msp_zero_obj a))) (Derives.hyp (by simp))
  · apply Derives.orR
    exact eq_trans_obj (eq_symm_object (Derives.weak (by simp) (msp_zero_obj a))) (Derives.hyp (by simp))

-- Genuine object law of excluded middle in this historical classical calculus.
theorem em_obj {n : Nat} (p : Form n) : Derives [] (.or p (.not p)) := by
  apply Derives.dne
  apply Derives.notI
  have hp : Derives [.not (.or p (.not p))] (.not p) := by
    apply Derives.notI
    have h1 : Derives [p,.not (.or p (.not p))] (.not (.or p (.not p))) := Derives.hyp (by simp)
    have h2 : Derives [p,.not (.or p (.not p))] p := Derives.hyp (by simp)
    exact Derives.notE h1 (Derives.orL h2)
  have h : Derives [.not (.or p (.not p))] (.not (.or p (.not p))) := Derives.hyp (by simp)
  exact Derives.notE h (Derives.orR hp)

theorem unary_congr_obj {n : Nat} {Γ : List (Form n)} (f : Code 1) (a b : Term n)
    (he : Derives Γ (.eq a b)) : Derives Γ (.eq (unary f a) (unary f b)) := by
  let p : Form (n+1) := .eq (weaken (unary f a)) (unary f (.var 0))
  have hpa : instanceOf p a = .eq (unary f a) (unary f a) := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  have hpb : instanceOf p b = .eq (unary f a) (unary f b) := by
    unfold p instanceOf subst; rw [subst_weaken_term]; rfl
  rw [←hpb]
  apply Derives.eqReplace p a b he
  rw [hpa]; exact Derives.eqRefl _

theorem appY_unary (f : Code 1) (a : Term 1) : appY f a = unary f a := by
  unfold appY unary
  congr; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => exact Fin.elim0 k

theorem subst_unary {n m : Nat} (s : Sub n m) (f : Code 1) (a : Term n) :
    substTerm s (unary f a) = unary f (substTerm s a) := rfl

theorem bool_intro {n : Nat} {Γ : List (Form n)} (a : Term n) (b : Bool)
    (he : Derives Γ (.eq a (cv b))) : Derives Γ (boolForm a) := by
  cases b
  · exact Derives.orL he
  · exact Derives.orR he

-- Complete actual Boolean-membership proof for constant-digit Code, using
-- historical parity decomposition, no order-transitivity hypothesis.
theorem const_digit_boolean {n : Nat} (f : Code 1) (b0 b1 bz : Bool) (a : Term n)
    (hz : Derives [] (.eq (appY f z) (cv bz)))
    (he : Derives [] (.imp (.not (.eq (.var 0) z)) (.eq (appY f (mul two (.var 0))) (cv b0))))
    (ho : Derives [] (.eq (appY f (succ (mul two (.var 0)))) (cv b1))) :
    Derives [] (boolForm (unary f a)) := by
  let h := mspT a C1
  let even := mulT C2 h
  let odd := succT even
  have hz' : Derives [] (.eq (unary f C0) (cv bz : Term 1)) := by
    rw [appY_unary] at hz; exact hz
  have hzero : Derives [] (.eq (unary f C0) (cv bz : Term n)) := by
    have hs := Derives.sub (fun _=>a) hz'
    simpa only [List.map_nil,subst,subst_unary,subst_const_zero,subst_cv] using hs
  have he' : Derives [] (.imp (.not (.eq (.var 0) (C0:Term 1)))
      (.eq (unary f (mulT C2 (.var 0))) (cv b0))) := by
    rw [mulT_eq,←appY_unary]; exact he
  have ho' : Derives [] (.eq (unary f (succT (mulT C2 (.var 0)))) (cv b1 : Term 1)) := by
    rw [mulT_eq,←appY_unary]; exact ho
  have hc2 : substTerm (fun _=>h) (C2 : Term 1) = (C2 : Term n) := by
    change substTerm (fun _=>h) (succT C1) = _; rw [subst_succT,subst_const_one]; rfl
  have hev : Derives [] (.imp (.not (.eq h C0)) (.eq (unary f even) (cv b0))) := by
    have hs := Derives.sub (fun _=>h) he'
    simpa only [List.map_nil,subst,subst_unary,subst_const_zero,subst_cv,mulT,subst_binary,hc2,substTerm,even] using hs
  have hod : Derives [] (.eq (unary f odd) (cv b1)) := by
    have hs := Derives.sub (fun _=>h) ho'
    simpa only [List.map_nil,subst,subst_unary,subst_cv,subst_succT,mulT,subst_binary,hc2,substTerm,odd,even] using hs
  have hpar : Derives [] (.or (.eq a even) (.eq a odd)) := parity_obj a
  apply Derives.orE hpar
  · have hem : Derives [.eq a even] (.or (.eq h C0) (.not (.eq h C0))) :=
      Derives.weak (by simp) (em_obj _)
    apply Derives.orE hem
    · let G : List (Form n) := [.eq h C0,.eq a even]
      have hh : Derives G (.eq h C0) := Derives.hyp (by simp [G])
      have ha : Derives G (.eq a even) := Derives.hyp (by simp [G])
      have h2 : Derives G (.eq even (mulT C2 C0)) := binary_congr_right .mul C2 h C0 hh
      have h3 : Derives G (.eq a C0) :=
        eq_trans_obj ha (eq_trans_obj h2 (Derives.weak (by simp) (mul_zero_obj C2)))
      exact bool_intro _ bz (eq_trans_obj (unary_congr_obj f _ _ h3) (Derives.weak (by simp) hzero))
    · let G : List (Form n) := [.not (.eq h C0),.eq a even]
      have hh : Derives G (.not (.eq h C0)) := Derives.hyp (by simp [G])
      have ha : Derives G (.eq a even) := Derives.hyp (by simp [G])
      have hs := Derives.impE (Derives.weak (by simp) hev) hh
      exact bool_intro _ b0 (eq_trans_obj (unary_congr_obj f _ _ ha) hs)
  · have ha : Derives [.eq a odd] (.eq a odd) := Derives.hyp (by simp)
    exact bool_intro _ b1 (eq_trans_obj (unary_congr_obj f _ _ ha) (Derives.weak (by simp) hod))

theorem bit_boolean {n : Nat} (a : Term n) : Derives [] (boolForm (unary bit0Code a)) :=
  const_digit_boolean bit0Code false true false a bit_zero_obj bit_even_obj bit_odd_obj

theorem zero_boolean {n : Nat} (a : Term n) : Derives [] (boolForm (zeroT a)) :=
  const_digit_boolean zcheckCode false false true a zero_zero_obj zero_even_obj zero_odd_obj

theorem proof_factor1_boolean : Derives [] (boolForm proofFactors.1) := zero_boolean _
theorem proof_factor2_boolean : Derives [] (boolForm proofFactors.2) := bit_boolean _

-- The actual proofStep Boolean closure, without transitivity or mulClosure.
-- Logical equality transport turns Boolean of the exact expression into
-- Boolean of the actual composed Code result.
theorem bool_replace {n : Nat} {Γ : List (Form n)} (a b : Term n)
    (he : Derives Γ (.eq a b)) (h : Derives Γ (boolForm a)) : Derives Γ (boolForm b) := by
  apply Derives.orE h
  · exact Derives.orL (eq_trans_obj (eq_symm_object (Derives.weak (by intro q hq; simp [hq]) he)) (Derives.hyp (by simp)))
  · exact Derives.orR (eq_trans_obj (eq_symm_object (Derives.weak (by intro q hq; simp [hq]) he)) (Derives.hyp (by simp)))

theorem proof_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app proofStep (vars 7)))) := by
  apply Derives.impI
  rw [exact_proof_step]
  let t := mulT (.var 0 : Term 7) (mulT proofFactors.1 proofFactors.2)
  have hc : Derives [boolForm (.var 0)] (.eq (.app (.compose t) (vars 7)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) :=
    bool_mul_obj _ _ (Derives.hyp (by simp))
      (bool_mul_obj _ _ (Derives.weak (by simp) proof_factor1_boolean) (Derives.weak (by simp) proof_factor2_boolean))
  exact bool_replace _ _ (eq_symm_object hc) hb

theorem base_step_boolean : Derives [] (.imp (boolForm (.var 0)) (boolForm (.app baseStep (vars 5)))) := by
  apply Derives.impI
  unfold baseStep
  let t := mulT (.var 0 : Term 5) (zeroT (mspT (sliceT (.var 2) (.var 3) (lenT (.var 1))) (.var 4)))
  have hc : Derives [boolForm (.var 0)] (.eq (.app (.compose t) (vars 5)) t) := Derives.ax (Ax.term t)
  have hb : Derives [boolForm (.var 0)] (boolForm t) :=
    bool_mul_obj _ _ (Derives.hyp (by simp)) (Derives.weak (by simp) (zero_boolean _))
  exact bool_replace _ _ (eq_symm_object hc) hb

-- Specialize the Boolean prior condition directly to the actual proof/base
-- step; no generic a<=1 -> Boolean conversion is needed.
theorem proof_step_bool_guard : Derives [] (.imp (boolForm (.var 0)) (.le (.app proofStep (vars 7)) C1)) := by
  apply Derives.impI
  exact bool_to_bound _ (Derives.impE (Derives.weak (by simp) proof_step_boolean) (Derives.hyp (by simp)))
theorem base_step_bool_guard : Derives [] (.imp (boolForm (.var 0)) (.le (.app baseStep (vars 5)) C1)) := by
  apply Derives.impI
  exact bool_to_bound _ (Derives.impE (Derives.weak (by simp) base_step_boolean) (Derives.hyp (by simp)))

#print axioms bool_replace
#print axioms proof_step_boolean
#print axioms base_step_boolean
#print axioms proof_step_bool_guard
#print axioms base_step_bool_guard
#print axioms bool_intro
#print axioms const_digit_boolean
#print axioms bit_boolean
#print axioms zero_boolean
#print axioms proof_factor1_boolean
#print axioms proof_factor2_boolean
#print axioms parity_obj
#print axioms em_obj
#print axioms unary_congr_obj
#print axioms const_digit_zero
#print axioms bit_zero_obj
#print axioms zero_zero_obj
#print axioms compose_const_obj
#print axioms cv_le_one
#print axioms const_digit_even
#print axioms const_digit_odd
#print axioms bit_even_obj
#print axioms bit_odd_obj
#print axioms zero_even_obj
#print axioms zero_odd_obj
#print axioms succ_order_obj
#print axioms trans_apply
#print axioms bounded_to_bool
#print axioms mulClosure_from_trans
#print axioms binary_congr_left
#print axioms binary_congr_right
#print axioms mul_succ_obj
#print axioms mul_01_obj
#print axioms mul_11_obj
#print axioms ground_mul_bits
#print axioms bool_mul_branch
#print axioms bool_mul_obj
#print axioms bool_to_bound
#print axioms eq_trans_obj
#print axioms mul_zero_obj
#print axioms add_zero_obj
#print axioms add_01_obj
end
end D2050
