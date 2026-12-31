import ChoiceGuard3646
namespace G3646
open G3510 G3630 G3638
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect ATG.BinaryPVSharpSearch1071
noncomputable section
set_option maxHeartbeats 4000000

theorem chooseCongrRight3646 {n:Nat}{Γ:List (Form n)}(s a:Term n){b c:Term n}
    (h:Derives Γ (.eq b c)):
    Derives Γ (.eq (chooseT s a b) (chooseT s a c)):=by
  let q:Form (n+1):=.eq (weaken (chooseT s a b)) (chooseT (weaken s) (weaken a) (.var 0))
  have hq (v:Term n):instanceOf q v=.eq (chooseT s a b) (chooseT s a v):=by
    unfold q instanceOf subst;rw [instantiateWeaken,subChoose3638,instantiateWeaken,instantiateWeaken];rfl
  rw [←hq c]
  apply Derives.eqReplace q b c h
  rw [hq b];exact Derives.eqRefl _

theorem chooseCongrLeft3646 {n:Nat}{Γ:List (Form n)}(s b:Term n){a c:Term n}
    (h:Derives Γ (.eq a c)):
    Derives Γ (.eq (chooseT s a b) (chooseT s c b)):=by
  let q:Form (n+1):=.eq (weaken (chooseT s a b)) (chooseT (weaken s) (.var 0) (weaken b))
  have hq (v:Term n):instanceOf q v=.eq (chooseT s a b) (chooseT s v b):=by
    unfold q instanceOf subst;rw [instantiateWeaken,subChoose3638,instantiateWeaken,instantiateWeaken];rfl
  rw [←hq c]
  apply Derives.eqReplace q a c h
  rw [hq a];exact Derives.eqRefl _

def noHit3646 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):Form m:=
  .and (.eq (selectCall3638 p u a) z) (.eq (query3638 p (len u) a) z)

-- Exact next expression is zero on two supplied genuine zero tests.
-- No reflexivity, monotonic-order or additive-bound premise is needed.
theorem noHit_next3646 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):
    Derives [] (.imp (noHit3646 p u a) (.eq (selectNext3638 p u a) z)):=by
  apply Derives.impI
  let Γ:List (Form m):=[noHit3646 p u a]
  let s:=selectCall3638 p u a
  let q:=query3638 p (len u) a
  let v:=chooseT q (succ (len u)) z
  have h:Derives Γ (noHit3646 p u a):=Derives.hyp (by simp [Γ])
  have hs:Derives Γ (.eq s z):=Derives.andL h
  have hq:Derives Γ (.eq q z):=Derives.andR h
  have hv:Derives Γ (.eq v z):=
    eqTrans (chooseCongr3646 (succ (len u)) z hq) (bareWeak (choose_zero_right3646 (succ (len u))))
  have h1:Derives Γ (.eq (selectNext3638 p u a) (chooseT z s v)):=
    chooseCongr3646 s v hs
  have h2:Derives Γ (.eq (chooseT z s v) (chooseT z s z)):=
    chooseCongrRight3646 z s hv
  exact eqTrans h1 (eqTrans h2 (bareWeak (choose_zero_right3646 s)))

theorem noHit_guard3646 {n m:Nat}(p:Code (n+1))(u c:Term m)(a:Fin n→Term m):
    Derives [] (.imp (noHit3646 p u a) (.le (selectNext3638 p u a) (len c))):=by
  apply Derives.impI
  have h:Derives [noHit3646 p u a] (noHit3646 p u a):=Derives.hyp (by simp)
  have hn:=Derives.impE (bareWeak (noHit_next3646 p u a)) h
  exact leReplaceL (eqSym hn) (bareWeak (zeroLe (len c)))

-- Actual bare unguarded no-hit step on a valid even clock (the only
-- retained side condition u≠0 is the actual even notation axiom).
theorem noHit_even3646 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):
    Derives [] (.imp (.and (.not (.eq u z)) (noHit3646 p u a))
      (.eq (selectCall3638 p (mul two u) a) z)):=by
  apply Derives.impI
  let Γ:List (Form m):=[.and (.not (.eq u z)) (noHit3646 p u a)]
  have h:Derives Γ (.and (.not (.eq u z)) (noHit3646 p u a)):=Derives.hyp (by simp [Γ])
  have hb:=Derives.impE (bareWeak (noHit_guard3646 p u (mul two u) a)) (Derives.andR h)
  have hn:=Derives.impE (bareWeak (noHit_next3646 p u a)) (Derives.andR h)
  exact eqTrans (Derives.impE (bareWeak (select_even_guard3638 p u a))
    (Derives.andI (Derives.andL h) hb)) hn

-- Actual bare unguarded no-hit step on an odd clock, including u=0.
theorem noHit_odd3646 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):
    Derives [] (.imp (noHit3646 p u a)
      (.eq (selectCall3638 p (succ (mul two u)) a) z)):=by
  apply Derives.impI
  have h:Derives [noHit3646 p u a] (noHit3646 p u a):=Derives.hyp (by simp)
  have hb:=Derives.impE (bareWeak (noHit_guard3646 p u (succ (mul two u)) a)) h
  have hn:=Derives.impE (bareWeak (noHit_next3646 p u a)) h
  exact eqTrans (Derives.impE (bareWeak (select_odd_guard3638 p u a)) hb) hn

-- Exact nonzero-clock local recursive step without having to know
-- whether the child is even or odd. Here the parent is msp(c,1).
theorem noHit_parent3646 {n m:Nat}(p:Code (n+1))(c:Term m)(a:Fin n→Term m):
    Derives [] (.imp (.and (.not (.eq c z)) (noHit3646 p (ms c one) a))
      (.eq (selectCall3638 p c a) z)):=by
  apply Derives.impI
  let u:=ms c one
  let K:Form m:=.and (.not (.eq c z)) (noHit3646 p u a)
  have hK:Derives [K] K:=Derives.hyp (by simp)
  have hpar:Derives [K] (.or (.eq c (mul two u)) (.eq c (succ (mul two u)))):=bareWeak (parity c)
  have congrC {Γ:List (Form m)}{v:Term m}(h:Derives Γ (.eq c v)):
      Derives Γ (.eq (selectCall3638 p c a) (selectCall3638 p v a)):=by
    let q:Form (m+1):=.eq (weaken (selectCall3638 p c a)) (selectCall3638 p (.var 0) (fun j=>weaken (a j)))
    have hq (b:Term m):instanceOf q b=.eq (selectCall3638 p c a) (selectCall3638 p b a):=by
      unfold q instanceOf subst
      rw [instantiateWeaken]
      change Form.eq _ (Term.app (selectRaw p) (fun j=>substTerm (plug b) (Fin.cases (.var 0) (fun k=>weaken (a k)) j)))=_
      congr 2
      funext j;cases j using Fin.cases
      · rfl
      · exact instantiateWeaken b _
    rw [←hq v]; apply Derives.eqReplace q c v h
    rw [hq c];exact Derives.eqRefl _
  apply Derives.orE hpar
  · let Γ:List (Form m):=[.eq c (mul two u),K]
    have he:Derives Γ (.eq c (mul two u)):=Derives.hyp (by simp [Γ])
    have hn:Derives Γ (.not (.eq c z)):=Derives.andL (weakCons _ hK)
    have hu:Derives Γ (.not (.eq u z)):=by
      apply Derives.notI
      have hz:Derives (.eq u z::Γ) (.eq u z):=Derives.hyp (by simp)
      have hm:Derives (.eq u z::Γ) (.eq (mul two u) (mul two z)):=binary_congrR .mul two hz
      exact Derives.notE (weakCons _ hn)
        (eqTrans (weakCons _ he) (eqTrans hm (bareWeak (mulZero two))))
    have hno:Derives Γ (noHit3646 p u a):=Derives.andR (weakCons _ hK)
    exact eqTrans (congrC he) (Derives.impE (bareWeak (noHit_even3646 p u a)) (Derives.andI hu hno))
  · let Γ:List (Form m):=[.eq c (succ (mul two u)),K]
    have he:Derives Γ (.eq c (succ (mul two u))):=Derives.hyp (by simp [Γ])
    have hno:Derives Γ (noHit3646 p u a):=Derives.andR (weakCons _ hK)
    exact eqTrans (congrC he) (Derives.impE (bareWeak (noHit_odd3646 p u a)) hno)

#print axioms chooseCongrRight3646
#print axioms chooseCongrLeft3646
#print axioms noHit_next3646
#print axioms noHit_guard3646
#print axioms noHit_even3646
#print axioms noHit_odd3646
#print axioms noHit_parent3646
end
end G3646
