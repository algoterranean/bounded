import SelectBase3638
namespace G3638
open G3510 G3630 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVSelect
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVIteration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def selectCall3638 {n m:Nat}(p:Code (n+1))(c:Term m)(a:Fin n→Term m):Term m:=
  .app (selectRaw p) (Fin.cases c a)
def query3638 {n m:Nat}(p:Code (n+1))(j:Term m)(a:Fin n→Term m):Term m:=.app p (Fin.cases j a)
def selectNext3638 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):Term m:=
  chooseT (selectCall3638 p u a) (selectCall3638 p u a)
    (chooseT (query3638 p (len u) a) (succ (len u)) z)
def stepAt3638 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):Term m:=
  .app (selectH3638 p) (Fin.cases (selectCall3638 p u a) (Fin.cases u a))

theorem subChoose3638 {n m:Nat}(s:Sub n m)(a b c:Term n):
    substTerm s (chooseT a b c)=chooseT (substTerm s a) (substTerm s b) (substTerm s c):=by
  change Term.app chooseCode _=Term.app chooseCode _
  congr 1;funext j;fin_cases j <;> rfl

theorem selectStep_expand3638 {n m:Nat}(p:Code (n+1))(w j:Term m)(a:Fin n→Term m):
    Derives [] (.eq (.app (selectStep p) (Fin.cases w (Fin.cases j a)))
      (chooseT w w (chooseT (query3638 p j a) (succ j) z))):=by
  let t:Term (n+2):=chooseT (.var 0) (.var 0)
    (chooseT (.app p (fun k=>.var k.succ)) (succ (.var 1)) z)
  let s:Sub (n+2) m:=Fin.cases w (Fin.cases j a)
  have h:=compose_inst3630 t s
  have ht:substTerm s t=chooseT w w (chooseT (query3638 p j a) (succ j) z):=by
    unfold t
    simp only [subChoose3638,subSucc,sub_zero3622]
    have he:substTerm s (.app p (fun k=>.var k.succ))=query3638 p j a:=by
      change Term.app p _=Term.app p _
      congr 1 <;> funext k <;> cases k using Fin.cases <;> rfl
    rw [he]
    rfl
  rw [ht] at h
  exact h

theorem stepAt_expand3638 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):
    Derives [] (.eq (stepAt3638 p u a) (selectNext3638 p u a)):=by
  let t:Term (n+2):=.app (selectStep p)
    (Fin.cases (.var 0) (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ)))
  let s:Sub (n+2) m:=Fin.cases (selectCall3638 p u a) (Fin.cases u a)
  have h:=compose_inst3630 t s
  have ht:substTerm s t=
    .app (selectStep p) (Fin.cases (selectCall3638 p u a) (Fin.cases (len u) a)):=by
    change Term.app (selectStep p) _=Term.app (selectStep p) _
    congr 1;funext j;cases j using Fin.cases
    · rfl
    · rename_i j;cases j using Fin.cases <;> rfl
  rw [ht] at h
  exact eqTrans h (selectStep_expand3638 p (selectCall3638 p u a) (len u) a)

theorem appStep_args3638 {n m:Nat}(f:Code (n+2))(u v:Term (n+1))(s:Sub (n+1) m):
    substTerm s (appStep f u v)=.app f (Fin.cases (substTerm s u) (Fin.cases (substTerm s v) (fun j=>s j.succ))):=by
  change Term.app f _=Term.app f _
  congr 1;funext j;cases j using Fin.cases
  · rfl
  · rename_i j;cases j using Fin.cases <;>rfl

-- Actual even/odd equations remain guarded by the explicit next value.
-- This is the precise arithmetic obligation to make first-match iterative.
theorem select_even_guard3638 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):
    Derives [] (.imp (.and (.not (.eq u z)) (.le (selectNext3638 p u a) (len (mul two u))))
      (.eq (selectCall3638 p (mul two u) a) (selectNext3638 p u a))) :=by
  let y:Term (n+1):=.var 0
  have h:Derives [] (embedOpen (.imp
    (.and (.not (.eq y z)) (.le (appStep (selectH3638 p) (appY (selectRaw p) y) y) (appY (selectB3638 n) (mul two y))))
    (.eq (appY (selectRaw p) (mul two y)) (appStep (selectH3638 p) (appY (selectRaw p) y) y)))):=by
    apply Derives.ax
    exact Ax.notation (selectG3638 n) (selectH3638 p) (selectH3638 p) (selectB3638 n) _
      (by simp [notationAxioms,selectRaw_eq3638,y,yVar])
  let s:Sub (n+1) m:=Fin.cases u a
  have hs:=Derives.sub s h
  simp only [List.map_nil,embedOpen,subst,appStep_args3638,appY_args3638,subMul,subTwo,sub_zero3622,substTerm,y] at hs
  have hh:Derives [] (.imp (.and (.not (.eq u z))
    (.le (stepAt3638 p u a) (.app (selectB3638 n) (Fin.cases (mul two u) a))))
    (.eq (selectCall3638 p (mul two u) a) (stepAt3638 p u a))) :=hs
  apply Derives.impI
  let Γ:List (Form m):=[.and (.not (.eq u z)) (.le (selectNext3638 p u a) (len (mul two u)))]
  have hc:Derives Γ (.and (.not (.eq u z)) (.le (selectNext3638 p u a) (len (mul two u)))):=Derives.hyp (by simp [Γ])
  have he:Derives Γ (.eq (stepAt3638 p u a) (selectNext3638 p u a)):=bareWeak (stepAt_expand3638 p u a)
  have hb:Derives Γ (.eq (.app (selectB3638 n) (Fin.cases (mul two u) a)) (len (mul two u))):=
    bareWeak (selectB_eq3638 _)
  have hg:=leReplaceR (eqSym hb) (leReplaceL (eqSym he) (Derives.andR hc))
  exact eqTrans (Derives.impE (bareWeak hh) (Derives.andI (Derives.andL hc) hg)) he

theorem select_odd_guard3638 {n m:Nat}(p:Code (n+1))(u:Term m)(a:Fin n→Term m):
    Derives [] (.imp (.le (selectNext3638 p u a) (len (succ (mul two u))))
      (.eq (selectCall3638 p (succ (mul two u)) a) (selectNext3638 p u a))) :=by
  let y:Term (n+1):=.var 0
  have h:Derives [] (embedOpen (.imp
    (.le (appStep (selectH3638 p) (appY (selectRaw p) y) y) (appY (selectB3638 n) (succ (mul two y))))
    (.eq (appY (selectRaw p) (succ (mul two y))) (appStep (selectH3638 p) (appY (selectRaw p) y) y)))):=by
    apply Derives.ax
    exact Ax.notation (selectG3638 n) (selectH3638 p) (selectH3638 p) (selectB3638 n) _
      (by simp [notationAxioms,selectRaw_eq3638,y,yVar])
  let s:Sub (n+1) m:=Fin.cases u a
  have hs:=Derives.sub s h
  simp only [List.map_nil,embedOpen,subst,appStep_args3638,appY_args3638,subMul,subTwo,subSucc,substTerm,y] at hs
  have hh:Derives [] (.imp
    (.le (stepAt3638 p u a) (.app (selectB3638 n) (Fin.cases (succ (mul two u)) a)))
    (.eq (selectCall3638 p (succ (mul two u)) a) (stepAt3638 p u a))) :=hs
  apply Derives.impI
  let Γ:List (Form m):=[.le (selectNext3638 p u a) (len (succ (mul two u)))]
  have hc:Derives Γ (.le (selectNext3638 p u a) (len (succ (mul two u)))):=Derives.hyp (by simp [Γ])
  have he:Derives Γ (.eq (stepAt3638 p u a) (selectNext3638 p u a)):=bareWeak (stepAt_expand3638 p u a)
  have hb:Derives Γ (.eq (.app (selectB3638 n) (Fin.cases (succ (mul two u)) a)) (len (succ (mul two u)))):=
    bareWeak (selectB_eq3638 _)
  have hg:=leReplaceR (eqSym hb) (leReplaceL (eqSym he) hc)
  exact eqTrans (Derives.impE (bareWeak hh) hg) he

#print axioms selectStep_expand3638
#print axioms stepAt_expand3638
#print axioms select_even_guard3638
#print axioms select_odd_guard3638
end
end G3638
