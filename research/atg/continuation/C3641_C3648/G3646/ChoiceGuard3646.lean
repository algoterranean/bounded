import SelectStep3638
namespace G3646
open G3510 G3630 G3638
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVSelect
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Exact old chooseCode, not an added conditional function symbol.
def chooseG3646:Code 2:=.compose (.var 1)
def chooseH3646:Code 4:=.compose (.var 2)
def chooseB3646:Code 3:=.compose (add (.var 1) (.var 2))
theorem chooseCode_eq3646:chooseCode=.notation chooseG3646 chooseH3646 chooseH3646 chooseB3646:=rfl

theorem chooseBound3646 {n:Nat}(s a b:Term n):
    Derives [] (.eq (.app chooseB3646 ![s,a,b]) (add a b)):=by
  have h:=compose_inst3630 (add (.var 1:Term 3) (.var 2)) (![s,a,b]:Sub 3 n)
  simpa only [chooseB3646,subAdd,substTerm] using h

-- Bare equality replacement in the actual conditional's selector slot.
theorem chooseCongr3646 {n:Nat}{Γ:List (Form n)}{s t:Term n}(a b:Term n)
    (h:Derives Γ (.eq s t)):
    Derives Γ (.eq (chooseT s a b) (chooseT t a b)):=by
  let q:Form (n+1):=.eq (weaken (chooseT s a b)) (chooseT (.var 0) (weaken a) (weaken b))
  have hq (v:Term n):instanceOf q v=.eq (chooseT s a b) (chooseT v a b):=by
    unfold q instanceOf subst;rw [instantiateWeaken,subChoose3638,instantiateWeaken,instantiateWeaken];rfl
  rw [←hq t]
  apply Derives.eqReplace q s t h
  rw [hq s]; exact Derives.eqRefl _

theorem choose_zero_guard3646 {n:Nat}(a b:Term n):
    Derives [] (.imp (.le b (add a b)) (.eq (chooseT z a b) b)):=by
  have h:Derives [] (embedOpen (.imp (.le (appBase chooseG3646) (appY chooseB3646 z))
      (.eq (appY chooseCode z) (appBase chooseG3646)))):=by
    apply Derives.ax
    exact Ax.notation chooseG3646 chooseH3646 chooseH3646 chooseB3646 _
      (by simp [notationAxioms,chooseCode_eq3646,yVar])
  let σ:Sub 3 n:=![z,a,b]
  have hs:=Derives.sub σ h
  simp only [List.map_nil,embedOpen,subst,appBase_args3638,appY_args3638,sub_zero3622] at hs
  have hh:Derives [] (.imp (.le (.app chooseG3646 ![a,b]) (.app chooseB3646 ![z,a,b]))
      (.eq (chooseT z a b) (.app chooseG3646 ![a,b]))) :=by
    have he:(fun j:Fin 2=>σ j.succ)=![a,b]:=by funext j;fin_cases j <;>rfl
    rw [he] at hs
    exact hs
  have hg:Derives [] (.eq (.app chooseG3646 ![a,b]) b):=
    compose_inst3630 (.var 1:Term 2) ![a,b]
  have hb:=chooseBound3646 z a b
  apply Derives.impI
  have hc:Derives [.le b (add a b)] (.le b (add a b)):=Derives.hyp (by simp)
  have hguard:=leReplaceR (eqSym (bareWeak hb)) (leReplaceL (eqSym (bareWeak hg)) hc)
  exact eqTrans (Derives.impE (bareWeak hh) hguard) (bareWeak hg)

def chooseStepTerm3646 {n:Nat}(u a b:Term n):Term n:=
  .app chooseH3646 ![chooseT u a b,u,a,b]

theorem chooseStepTerm_eq3646 {n:Nat}(u a b:Term n):
    Derives [] (.eq (chooseStepTerm3646 u a b) a):=
  compose_inst3630 (.var 2:Term 4) ![chooseT u a b,u,a,b]

theorem choose_even_guard3646 {n:Nat}(u a b:Term n):
    Derives [] (.imp (.and (.not (.eq u z)) (.le a (add a b)))
      (.eq (chooseT (mul two u) a b) a)):=by
  let y:Term 3:=.var 0
  have h:Derives [] (embedOpen (.imp
    (.and (.not (.eq y z)) (.le (appStep chooseH3646 (appY chooseCode y) y) (appY chooseB3646 (mul two y))))
    (.eq (appY chooseCode (mul two y)) (appStep chooseH3646 (appY chooseCode y) y)))):=by
    apply Derives.ax
    exact Ax.notation chooseG3646 chooseH3646 chooseH3646 chooseB3646 _
      (by simp [notationAxioms,chooseCode_eq3646,y,yVar])
  let σ:Sub 3 n:=![u,a,b]
  have hs:=Derives.sub σ h
  simp only [List.map_nil,embedOpen,subst,appStep_args3638,appY_args3638,subMul,subTwo,sub_zero3622,substTerm,y] at hs
  have hh:Derives [] (.imp (.and (.not (.eq u z))
      (.le (chooseStepTerm3646 u a b) (.app chooseB3646 ![mul two u,a,b])))
      (.eq (chooseT (mul two u) a b) (chooseStepTerm3646 u a b))) :=by
    have he:(fun j:Fin 2=>σ j.succ)=![a,b]:=by funext j;fin_cases j <;> rfl
    rw [he] at hs
    have hσ:σ 0=u:=rfl
    rw [hσ] at hs
    have hu:(Fin.cases u (![a,b]:Fin 2→Term n))=![u,a,b]:=by
      funext j;fin_cases j <;> rfl
    have hm:(Fin.cases (mul two u) (![a,b]:Fin 2→Term n))=![mul two u,a,b]:=by
      funext j;fin_cases j <;> rfl
    rw [hu,hm] at hs
    have hf:(Fin.cases (.app chooseCode ![u,a,b]) (![u,a,b]:Fin 3→Term n))=
      ![chooseT u a b,u,a,b]:=by funext j;fin_cases j <;>rfl
    rwa [hf] at hs
  have hg:=chooseStepTerm_eq3646 u a b
  have hb:=chooseBound3646 (mul two u) a b
  apply Derives.impI
  have hc:Derives [.and (.not (.eq u z)) (.le a (add a b))] (.and (.not (.eq u z)) (.le a (add a b))):=Derives.hyp (by simp)
  have hguard:=leReplaceR (eqSym (bareWeak hb)) (leReplaceL (eqSym (bareWeak hg)) (Derives.andR hc))
  exact eqTrans (Derives.impE (bareWeak hh) (Derives.andI (Derives.andL hc) hguard)) (bareWeak hg)

theorem choose_odd_guard3646 {n:Nat}(u a b:Term n):
    Derives [] (.imp (.le a (add a b)) (.eq (chooseT (succ (mul two u)) a b) a)):=by
  let y:Term 3:=.var 0
  have h:Derives [] (embedOpen (.imp
    (.le (appStep chooseH3646 (appY chooseCode y) y) (appY chooseB3646 (succ (mul two y))))
    (.eq (appY chooseCode (succ (mul two y))) (appStep chooseH3646 (appY chooseCode y) y)))):=by
    apply Derives.ax
    exact Ax.notation chooseG3646 chooseH3646 chooseH3646 chooseB3646 _
      (by simp [notationAxioms,chooseCode_eq3646,y,yVar])
  let σ:Sub 3 n:=![u,a,b]
  have hs:=Derives.sub σ h
  simp only [List.map_nil,embedOpen,subst,appStep_args3638,appY_args3638,subMul,subTwo,subSucc,substTerm,y] at hs
  have hh:Derives [] (.imp
      (.le (chooseStepTerm3646 u a b) (.app chooseB3646 ![succ (mul two u),a,b]))
      (.eq (chooseT (succ (mul two u)) a b) (chooseStepTerm3646 u a b))) :=by
    have he:(fun j:Fin 2=>σ j.succ)=![a,b]:=by funext j;fin_cases j <;> rfl
    rw [he] at hs
    have hσ:σ 0=u:=rfl
    rw [hσ] at hs
    have hu:(Fin.cases u (![a,b]:Fin 2→Term n))=![u,a,b]:=by
      funext j;fin_cases j <;> rfl
    have hm:(Fin.cases (succ (mul two u)) (![a,b]:Fin 2→Term n))=![succ (mul two u),a,b]:=by
      funext j;fin_cases j <;> rfl
    rw [hu,hm] at hs
    have hf:(Fin.cases (.app chooseCode ![u,a,b]) (![u,a,b]:Fin 3→Term n))=
      ![chooseT u a b,u,a,b]:=by funext j;fin_cases j <;>rfl
    rwa [hf] at hs
  have hg:=chooseStepTerm_eq3646 u a b
  have hb:=chooseBound3646 (succ (mul two u)) a b
  apply Derives.impI
  have hc:Derives [.le a (add a b)] (.le a (add a b)):=Derives.hyp (by simp)
  have hguard:=leReplaceR (eqSym (bareWeak hb)) (leReplaceL (eqSym (bareWeak hg)) hc)
  exact eqTrans (Derives.impE (bareWeak hh) hguard) (bareWeak hg)

theorem choose_nonzero_guard3646 {n:Nat}(s a b:Term n):
    Derives [] (.imp (.and (.not (.eq s z)) (.le a (add a b))) (.eq (chooseT s a b) a)):=by
  apply Derives.impI
  let K:Form n:=.and (.not (.eq s z)) (.le a (add a b))
  let u:=ms s one
  have hK:Derives [K] K:=Derives.hyp (by simp)
  have hpar:Derives [K] (.or (.eq s (mul two u)) (.eq s (succ (mul two u)))):=bareWeak (parity s)
  apply Derives.orE hpar
  · let Γ:List (Form n):=[.eq s (mul two u),K]
    have he:Derives Γ (.eq s (mul two u)):=Derives.hyp (by simp [Γ])
    have hn:Derives Γ (.not (.eq s z)):=Derives.andL (weakCons _ hK)
    have hu:Derives Γ (.not (.eq u z)):=by
      apply Derives.notI
      have hz:Derives (.eq u z::Γ) (.eq u z):=Derives.hyp (by simp)
      have hm:Derives (.eq u z::Γ) (.eq (mul two u) (mul two z)):=binary_congrR .mul two hz
      exact Derives.notE (weakCons _ hn)
        (eqTrans (weakCons _ he) (eqTrans hm (bareWeak (mulZero two))))
    have hh:=Derives.impE (bareWeak (choose_even_guard3646 u a b))
      (Derives.andI hu (Derives.andR (weakCons _ hK)))
    exact eqTrans (chooseCongr3646 a b he) hh
  · let Γ:List (Form n):=[.eq s (succ (mul two u)),K]
    have he:Derives Γ (.eq s (succ (mul two u))):=Derives.hyp (by simp [Γ])
    have hh:Derives Γ (.eq (chooseT (succ (mul two u)) a b) a):=
      Derives.impE (bareWeak (choose_odd_guard3646 u a b)) (Derives.andR (weakCons _ hK))
    exact eqTrans (chooseCongr3646 a b he) hh

-- This actual zero branch is unconditional, even for arbitrary left a:
-- the real bound is a+0=a, and 0≤a is a literal base axiom.
theorem choose_zero_right3646 {n:Nat}(a:Term n):
    Derives [] (.eq (chooseT z a z) z):=
  Derives.impE (choose_zero_guard3646 a z) (leReplaceR (eqSym (addZero a)) (zeroLe a))

#print axioms chooseBound3646
#print axioms chooseCongr3646
#print axioms choose_zero_guard3646
#print axioms chooseStepTerm_eq3646
#print axioms choose_even_guard3646
#print axioms choose_odd_guard3646
#print axioms choose_nonzero_guard3646
#print axioms choose_zero_right3646
end
end G3646
