import TesterGate3630
namespace G3638
open G3510 G3630 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVIteration
noncomputable section
set_option maxHeartbeats 4000000

def selectG3638 (n:Nat):Code n:=.compose z
def selectH3638 {n:Nat}(p:Code (n+1)):Code (n+2):=stepCode (selectStep p)
def selectB3638 (n:Nat):Code (n+1):=.compose (len (.var 0))
theorem selectRaw_eq3638 {n:Nat}(p:Code (n+1)):
    selectRaw p=.notation (selectG3638 n) (selectH3638 p) (selectH3638 p) (selectB3638 n):=rfl

theorem len_zero3638 (n:Nat):Derives [] (.eq (len (z:Term n)) z):=by
  have h:=base_inst3630 (.eq (len z) z) (by simp [basic12]) (fun _=>(z:Term n))
  simpa only [openSub,embedOpen,sub_zero3622,substTerm,len] using h

theorem appY_args3638 {n:Nat}(f:Code (n+1))(t:Term (n+1))(s:Sub (n+1) m):
    substTerm s (appY f t)=.app f (Fin.cases (substTerm s t) (fun j=>s j.succ)):=by
  change Term.app f _=Term.app f _
  congr 1;funext j;cases j using Fin.cases <;>rfl

theorem appBase_args3638 {n m:Nat}(f:Code n)(s:Sub (n+1) m):
    substTerm s (appBase f)=.app f (fun j=>s j.succ):=rfl

theorem selectB_eq3638 {n m:Nat}(s:Sub (n+1) m):
    Derives [] (.eq (.app (selectB3638 n) s) (len (s 0))):=
  compose_inst3630 (len (.var 0:Term (n+1))) s

theorem selectG_eq3638 {n m:Nat}(s:Sub n m):
    Derives [] (.eq (.app (selectG3638 n) s) z):=compose_zero3630 s

-- Exact arbitrary-parameter bound from the actual notation axiom. No
-- appeal to standard first-match semantics, not even a model assumption.
theorem select_bound3638 {n m:Nat}(p:Code (n+1))(c:Term m)(a:Fin n→Term m):
    Derives [] (.le (.app (selectRaw p) (Fin.cases c a)) (len c)):=by
  have h:Derives [] (embedOpen (.le (appY (selectRaw p) (.var 0)) (appY (selectB3638 n) (.var 0)))):=by
    apply Derives.ax
    exact Ax.notation (selectG3638 n) (selectH3638 p) (selectH3638 p) (selectB3638 n) _
      (by simp [notationAxioms,selectRaw_eq3638,yVar])
  let s:Sub (n+1) m:=Fin.cases c a
  have hh:Derives [] (.le (.app (selectRaw p) s) (.app (selectB3638 n) s)):=by
    have hs:=Derives.sub s h
    simp only [List.map_nil,embedOpen,subst,appY_args3638,substTerm] at hs
    have he:(Fin.cases (s 0) (fun j=>s j.succ))=s:=by
      funext j;cases j using Fin.cases <;> rfl
    rwa [he] at hs
  exact leReplaceR (selectB_eq3638 s) hh

-- Zero-clock equation, with actual base guard expressly discharged.
theorem select_zero3638 {n m:Nat}(p:Code (n+1))(a:Fin n→Term m):
    Derives [] (.eq (.app (selectRaw p) (Fin.cases z a)) z):=by
  have h:Derives [] (embedOpen (.imp (.le (appBase (selectG3638 n)) (appY (selectB3638 n) z))
    (.eq (appY (selectRaw p) z) (appBase (selectG3638 n))))) :=by
    apply Derives.ax
    exact Ax.notation (selectG3638 n) (selectH3638 p) (selectH3638 p) (selectB3638 n) _
      (by simp [notationAxioms,selectRaw_eq3638,yVar])
  let s:Sub (n+1) m:=Fin.cases z a
  have hs:=Derives.sub s h
  simp only [List.map_nil,embedOpen,subst,appY_args3638,appBase_args3638,sub_zero3622] at hs
  have hh:Derives [] (.imp (.le (.app (selectG3638 n) a) (.app (selectB3638 n) s))
    (.eq (.app (selectRaw p) s) (.app (selectG3638 n) a))) :=hs
  have hg:=selectG_eq3638 a
  have hb:=eqTrans (selectB_eq3638 s) (len_zero3638 m)
  have hguard:=leReplaceR (eqSym hb) (leReplaceL (eqSym hg) (zeroLe (z:Term m)))
  exact eqTrans (Derives.impE hh hguard) hg

theorem searchTerm_bound3638 {n:Nat}(p:Code (n+1))(c:Term n):
    Derives [] (.le (searchTerm p c) (len c)):=
  select_bound3638 p c Term.var

theorem searchTerm_zero3638 {n:Nat}(p:Code (n+1)):
    Derives [] (.eq (searchTerm p (z:Term n)) z):=
  select_zero3638 p Term.var

#print axioms selectRaw_eq3638
#print axioms len_zero3638
#print axioms selectB_eq3638
#print axioms selectG_eq3638
#print axioms select_bound3638
#print axioms select_zero3638
#print axioms searchTerm_bound3638
#print axioms searchTerm_zero3638
end
end G3638
