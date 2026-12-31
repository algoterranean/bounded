import BareArithmetic3630
namespace G3630
open G3510 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVNamedPower
noncomputable section
set_option maxHeartbeats 4000000

def ng3630:Code 0:=.compose one
def nh3630:Code 2:=.compose z
def nb3630:Code 1:=.compose one

theorem notCode_eq3630:notCode=.notation ng3630 nh3630 nh3630 nb3630:=rfl

theorem compose_one3630 {n m:Nat}(s:Sub n m):Derives [] (.eq (.app (.compose (one:Term n)) s) one):=by
  have h:=compose_inst3630 (one:Term n) s
  rwa [subOne] at h

theorem compose_zero3630 {n m:Nat}(s:Sub n m):Derives [] (.eq (.app (.compose (z:Term n)) s) z):=by
  have h:=compose_inst3630 (z:Term n) s
  rwa [sub_zero3622] at h

theorem appY_unary3630 (f:Code 1)(a:Term 1):appY f a=app1 f a:=by
  unfold appY app1;congr 1;funext j;fin_cases j;rfl

theorem not_zero3630_1:Derives [] (.eq (notT (z:Term 1)) one):=by
  have h:Derives [] (embedOpen (.imp (.le (appBase ng3630) (appY nb3630 z))
    (.eq (appY notCode z) (appBase ng3630)))):=by
    apply Derives.ax
    exact Ax.notation ng3630 nh3630 nh3630 nb3630 _ (by simp [notationAxioms,notCode_eq3630,yVar])
  have hg:Derives [] (.eq (appBase ng3630) one):=compose_one3630 _
  have hb:Derives [] (.eq (appY nb3630 z) one):=compose_one3630 _
  have hc:=leReplaceR (eqSym hb) (leReplaceL (eqSym hg) (oneLeOne 1))
  have hh:=eqTrans (Derives.impE h hc) hg
  simpa only [appY_unary3630] using hh

theorem not_even3630_1:Derives [] (.imp (.not (.eq (.var 0) z))
    (.eq (notT (mul two (.var 0:Term 1))) z)):=by
  let u:Term 1:=.var 0
  have h:Derives [] (embedOpen (.imp
    (.and (.not (.eq u z)) (.le (appStep nh3630 (appY notCode u) u) (appY nb3630 (mul two u))))
    (.eq (appY notCode (mul two u)) (appStep nh3630 (appY notCode u) u)))):=by
    apply Derives.ax
    exact Ax.notation ng3630 nh3630 nh3630 nb3630 _ (by simp [notationAxioms,notCode_eq3630,u,yVar])
  have hg:Derives [] (.eq (appStep nh3630 (appY notCode u) u) z):=compose_zero3630 _
  have hb:Derives [] (.eq (appY nb3630 (mul two u)) one):=compose_one3630 _
  have hc:=leReplaceR (eqSym hb) (leReplaceL (eqSym hg) (zeroLe (one:Term 1)))
  apply Derives.impI
  have hu:Derives [.not (.eq u z)] (.not (.eq u z)):=Derives.hyp (by simp)
  have he:Derives [.not (.eq u z)] (.eq (appY notCode (mul two u)) (appStep nh3630 (appY notCode u) u)):=
    Derives.impE (bareWeak h) (Derives.andI hu (bareWeak hc))
  have hh:=eqTrans he (bareWeak hg)
  simpa only [u,appY_unary3630] using hh

theorem not_odd3630_1:Derives [] (.eq (notT (succ (mul two (.var 0:Term 1)))) z):=by
  let u:Term 1:=.var 0
  have h:Derives [] (embedOpen (.imp
    (.le (appStep nh3630 (appY notCode u) u) (appY nb3630 (succ (mul two u))))
    (.eq (appY notCode (succ (mul two u))) (appStep nh3630 (appY notCode u) u)))):=by
    apply Derives.ax
    exact Ax.notation ng3630 nh3630 nh3630 nb3630 _ (by simp [notationAxioms,notCode_eq3630,u,yVar])
  have hg:Derives [] (.eq (appStep nh3630 (appY notCode u) u) z):=compose_zero3630 _
  have hb:Derives [] (.eq (appY nb3630 (succ (mul two u))) one):=compose_one3630 _
  have hc:=leReplaceR (eqSym hb) (leReplaceL (eqSym hg) (zeroLe (one:Term 1)))
  have hh:=eqTrans (Derives.impE h hc) hg
  simpa only [u,appY_unary3630] using hh

theorem subNot3630 {n m:Nat}(s:Sub n m)(a:Term n):substTerm s (notT a)=notT (substTerm s a):=rfl

theorem not_zero3630 (n:Nat):Derives [] (.eq (notT (z:Term n)) one):=by
  have h:=Derives.sub (fun _=>(z:Term n)) not_zero3630_1
  simpa only [List.map_nil,subst,subNot3630,sub_zero3622,subOne] using h
theorem not_even3630 {n:Nat}(u:Term n):Derives [] (.imp (.not (.eq u z))
    (.eq (notT (mul two u)) z)):=by
  have h:=Derives.sub (fun _=>u) not_even3630_1
  simpa only [List.map_nil,subst,subNot3630,subMul,subTwo,sub_zero3622,substTerm] using h
theorem not_odd3630 {n:Nat}(u:Term n):Derives [] (.eq (notT (succ (mul two u))) z):=by
  have h:=Derives.sub (fun _=>u) not_odd3630_1
  simpa only [List.map_nil,subst,subNot3630,subMul,subTwo,subSucc,sub_zero3622,substTerm] using h

theorem not_at_zero3630 {n:Nat}(a:Term n):
    Derives [] (.imp (.eq a z) (.eq (notT a) one)):=by
  apply Derives.impI
  have he:Derives [.eq a z] (.eq a z):=Derives.hyp (by simp)
  exact eqTrans (unary_congr notCode he) (bareWeak (not_zero3630 n))

-- Actual arbitrary input zero-test law. Uses only the existing notation
-- equations, parity decomposition at the real half, and base arithmetic.
theorem not_at_nonzero3630 {n:Nat}(a:Term n):
    Derives [] (.imp (.not (.eq a z)) (.eq (notT a) z)):=by
  apply Derives.impI
  let u:=ms a one
  have hh:Derives [.not (.eq a z)] (.or (.eq a (mul two u)) (.eq a (succ (mul two u)))):=
    bareWeak (parity a)
  apply Derives.orE hh
  · let Γ:List (Form n):=[.eq a (mul two u),.not (.eq a z)]
    have hE:Derives Γ (.eq a (mul two u)):=Derives.hyp (by simp [Γ])
    have hN:Derives Γ (.not (.eq a z)):=Derives.hyp (by simp [Γ])
    have hu:Derives Γ (.not (.eq u z)):=by
      apply Derives.notI
      have hz:Derives (.eq u z::Γ) (.eq u z):=Derives.hyp (by simp)
      have hm:Derives (.eq u z::Γ) (.eq (mul two u) (mul two z)):=binary_congrR .mul two hz
      have he:=eqTrans (weakCons _ hE) (eqTrans hm (bareWeak (mulZero two)))
      exact Derives.notE (weakCons _ hN) he
    exact eqTrans (unary_congr notCode hE) (Derives.impE (bareWeak (not_even3630 u)) hu)
  · let Γ:List (Form n):=[.eq a (succ (mul two u)),.not (.eq a z)]
    have hE:Derives Γ (.eq a (succ (mul two u))):=Derives.hyp (by simp [Γ])
    exact eqTrans (unary_congr notCode hE) (bareWeak (not_odd3630 u))

theorem nz_unfold3630 {n:Nat}(a:Term n):Derives [] (.eq (nzT a) (notT (notT a))):=
  compose_inst3630 (notT (notT (.var 0:Term 1))) (fun _=>a)

theorem nz_at_zero3630 {n:Nat}(a:Term n):
    Derives [] (.imp (.eq a z) (.eq (nzT a) z)):=by
  apply Derives.impI
  have hz:Derives [.eq a z] (.eq a z):=Derives.hyp (by simp)
  have he:=Derives.impE (bareWeak (not_at_zero3630 a)) hz
  have h1:Derives [.eq a z] (.eq (notT one) z):=
    Derives.impE (bareWeak (not_at_nonzero3630 (one:Term n))) (bareWeak (oneNeZero n))
  exact eqTrans (bareWeak (nz_unfold3630 a)) (eqTrans (unary_congr notCode he) h1)

theorem nz_at_nonzero3630 {n:Nat}(a:Term n):
    Derives [] (.imp (.not (.eq a z)) (.eq (nzT a) one)):=by
  apply Derives.impI
  have hz:Derives [.not (.eq a z)] (.not (.eq a z)):=Derives.hyp (by simp)
  have he:=Derives.impE (bareWeak (not_at_nonzero3630 a)) hz
  exact eqTrans (bareWeak (nz_unfold3630 a)) (eqTrans (unary_congr notCode he) (bareWeak (not_zero3630 n)))

theorem not_boolean3630 {n:Nat}(a:Term n):Derives [] (.or (.eq (notT a) z) (.eq (notT a) one)):=by
  apply Derives.orE (em3630 (.eq a z))
  · exact Derives.orR (Derives.impE (bareWeak (not_at_zero3630 a)) (Derives.hyp (by simp)))
  · exact Derives.orL (Derives.impE (bareWeak (not_at_nonzero3630 a)) (Derives.hyp (by simp)))

theorem nz_boolean3630 {n:Nat}(a:Term n):Derives [] (.or (.eq (nzT a) z) (.eq (nzT a) one)):=by
  apply Derives.orE (em3630 (.eq a z))
  · exact Derives.orL (Derives.impE (bareWeak (nz_at_zero3630 a)) (Derives.hyp (by simp)))
  · exact Derives.orR (Derives.impE (bareWeak (nz_at_nonzero3630 a)) (Derives.hyp (by simp)))

#print axioms not_zero3630_1
#print axioms not_even3630_1
#print axioms not_odd3630_1
#print axioms not_zero3630
#print axioms not_even3630
#print axioms not_odd3630
#print axioms not_at_zero3630
#print axioms not_at_nonzero3630
#print axioms nz_unfold3630
#print axioms nz_at_zero3630
#print axioms nz_at_nonzero3630
#print axioms not_boolean3630
#print axioms nz_boolean3630
end
end G3630
