import R2177RowObject
namespace G2188Walk
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 R2169 R2177
noncomputable section
set_option maxHeartbeats 8000000
def walkCode (H:Code 7):Code 6 := .notation (.compose (.var 3)) H H (.compose (.var 5))
def walkT {n:Nat}(H:Code 7)(y p b T a C:Term n):Term n:=.app (walkCode H) (args6 y p b T a C)
def stepT {n:Nat}(H:Code 7)(z y p b T a C:Term n):Term n:=.app H (args7 z y p b T a C)
section
variable {H : Code 7}
theorem walk_zero {n:Nat}{Γ:List (Form n)}(p b T a C:Term n)(h:Derives Γ (.le a C)):
    Derives Γ (.eq (walkT H C0 p b T a C) a):=by
  let g:Code 5:=.compose (.var 3)
  let bd:Code 6:=.compose (.var 5)
  have h0:Derives [] (embedOpen (.imp (.le (appBase g) (appY bd z))
      (.eq (appY (walkCode H) z) (appBase g)))):=by
    apply Derives.ax
    exact Ax.notation g H H bd _ (by simp [notationAxioms,walkCode,g,bd,yVar])
  let s:Sub 6 n:=args6 C0 p b T a C
  have hh:=Derives.sub s h0
  have hA:substTerm s (appBase g)=.app g (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C))))) := rfl
  have hY(f:Code 6):substTerm s (appY f z)=.app f (args6 C0 p b T a C):=by
    unfold appY
    change Term.app f _=Term.app f _
    congr;funext j
    cases j using Fin.cases with
    | zero=>change substTerm s z=C0;exact subst_zero_hist s
    | succ j=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        cases j using Fin.cases with
        | zero=>rfl
        | succ j=>
          cases j using Fin.cases with
          | zero=>rfl
          | succ j=>
            cases j using Fin.cases with
            | zero=>rfl
            | succ j=>
              cases j using Fin.cases with
              | zero=>rfl
              | succ j=>exact Fin.elim0 j
  have hr:Derives [] (.imp (.le (.app g (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C)))))) (rowBoundT C0 p b T a C))
      (.eq (walkT H C0 p b T a C) (.app g (Fin.cases p (Fin.cases b (Fin.cases T (Fin.cases a (fun _=>C)))))))) := by
    simpa only [List.map_nil,embedOpen,subst,hA,hY,walkT,rowBoundT,bd] using hh
  have hg:=rowBase_eq p b T a C
  have hc:=rowBound_eq C0 p b T a C
  exact eq_trans_obj (Derives.impE (weak0 hr) (replace_le_right (eq_symm_object (weak0 hc))
    (replace_le_left (eq_symm_object (weak0 hg)) h))) (weak0 hg)


theorem walkStepSub {n:Nat}(s:Sub 6 n)(y p b T a C:Term n)(h:s=args6 y p b T a C)
    (t u:Term 6):
    substTerm s (appStep H t u)=stepT H (substTerm s t) (substTerm s u) p b T a C:=by
  subst s
  unfold appStep stepT
  change Term.app H _=Term.app H _
  congr;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        cases j using Fin.cases with
        | zero=>rfl
        | succ j=>
          cases j using Fin.cases with
          | zero=>rfl
          | succ j=>
            cases j using Fin.cases with
            | zero=>rfl
            | succ j=>
              cases j using Fin.cases with
              | zero=>rfl
              | succ j=>exact Fin.elim0 j
theorem walk_digit {n:Nat}{Γ:List (Form n)}(y p b T a C:Term n)(e:Bool)
    (hn:if e then True else Derives Γ (.not (.eq y C0)))
    (hcap:Derives Γ (.le (stepT H (walkT H y p b T a C) y p b T a C) C)):
    Derives Γ (.eq (walkT H (digitT e y) p b T a C) (stepT H (walkT H y p b T a C) y p b T a C)):=by
  let g:Code 5:=.compose (.var 3)
  let bd:Code 6:=.compose (.var 5)
  let s:Sub 6 n:=args6 y p b T a C
  have hy:s 0=y:=rfl
  have hsuc(t:Term 6):substTerm s (succ t)=succT (substTerm s t):=rfl
  have hb:=rowBound_eq (digitT e y) p b T a C
  have hcap':Derives Γ (.le (stepT H (walkT H y p b T a C) y p b T a C) (rowBoundT (digitT e y) p b T a C)) :=
    replace_le_right (eq_symm_object (weak0 hb)) hcap
  cases e
  · have h0:Derives [] (embedOpen (.imp (.and (.not (.eq (.var 0) z))
        (.le (appStep H (appY (walkCode H) (.var 0)) (.var 0)) (appY bd (mul two (.var 0)))))
        (.eq (appY (walkCode H) (mul two (.var 0))) (appStep H (appY (walkCode H) (.var 0)) (.var 0))))) :=by
      apply Derives.ax
      exact Ax.notation g H H bd _ (by simp [notationAxioms,walkCode,g,bd,yVar])
    have hh:=Derives.sub s h0
    have hr:Derives [] (.imp (.and (.not (.eq y C0))
        (.le (stepT H (walkT H y p b T a C) y p b T a C) (rowBoundT (digitT false y) p b T a C)))
        (.eq (walkT H (digitT false y) p b T a C) (stepT H (walkT H y p b T a C) y p b T a C))) :=by
      simpa only [List.map_nil,embedOpen,subst,rowLoopY s y p b T a C rfl,walkStepSub s y p b T a C rfl,
        subst_mul_hist,subst_two_hist,subst_zero_hist,substTerm,hy,walkT,rowBoundT,digitT,mulT_eq,bd] using hh
    exact Derives.impE (weak0 hr) (Derives.andI hn hcap')
  · have h0:Derives [] (embedOpen (.imp
        (.le (appStep H (appY (walkCode H) (.var 0)) (.var 0)) (appY bd (succ (mul two (.var 0)))))
        (.eq (appY (walkCode H) (succ (mul two (.var 0)))) (appStep H (appY (walkCode H) (.var 0)) (.var 0))))) :=by
      apply Derives.ax
      exact Ax.notation g H H bd _ (by simp [notationAxioms,walkCode,g,bd,yVar])
    have hh:=Derives.sub s h0
    have hr:Derives [] (.imp
        (.le (stepT H (walkT H y p b T a C) y p b T a C) (rowBoundT (digitT true y) p b T a C))
        (.eq (walkT H (digitT true y) p b T a C) (stepT H (walkT H y p b T a C) y p b T a C))) :=by
      simpa only [List.map_nil,embedOpen,subst,rowLoopY s y p b T a C rfl,walkStepSub s y p b T a C rfl,
        subst_mul_hist,subst_two_hist,subst_zero_hist,hsuc,substTerm,hy,walkT,rowBoundT,digitT,mulT_eq,bd] using hh
    exact Derives.impE (weak0 hr) hcap'
theorem walk_congr {n:Nat}{Γ:List (Form n)}(y y' p b T a C:Term n)(h:Derives Γ (.eq y y')):
    Derives Γ (.eq (walkT H y p b T a C) (walkT H y' p b T a C)):=by
  let P:Form (n+1):=.eq (weaken (walkT H y p b T a C))
    (walkT H (.var 0) (weaken p) (weaken b) (weaken T) (weaken a) (weaken C))
  have hp(t:Term n):instanceOf P t=.eq (walkT H y p b T a C) (walkT H t p b T a C):=by
    unfold P instanceOf subst
    rw [subst_weaken_term]
    change Form.eq (walkT H y p b T a C) (.app (walkCode H) (fun j=>substTerm (plug t)
      (args6 (.var 0) (weaken p) (weaken b) (weaken T) (weaken a) (weaken C) j)))=_
    rw [subst_args6]
    simp only [subst_weaken_term,substTerm,plug,walkT];rfl
  rw [←hp y']
  apply Derives.eqReplace P y y' h
  rw [hp y];exact Derives.eqRefl _
theorem walk_half {n:Nat}{Γ:List (Form n)}(y p b T a C:Term n)(hn:Derives Γ (.not (.eq y C0)))
    (hc:Derives Γ (.le (stepT H (walkT H (mspT y C1) p b T a C) (mspT y C1) p b T a C) C)):
    Derives Γ (.eq (walkT H y p b T a C) (stepT H (walkT H (mspT y C1) p b T a C) (mspT y C1) p b T a C)):=by
  let v:=mspT y C1
  have hp:Derives Γ (.or (.eq y (digitT false v)) (.eq y (digitT true v))) :=weak0 (parity_obj y)
  apply Derives.orE hp
  · have he:Derives (.eq y (digitT false v)::Γ) (.eq y (digitT false v)):=Derives.hyp (by simp)
    have hv:Derives (.eq y (digitT false v)::Γ) (.not (.eq v C0)):=by
      apply Derives.notI
      have hz:Derives (.eq v C0::.eq y (digitT false v)::Γ) (.eq v C0):=Derives.hyp (by simp)
      have ht:=eq_trans_obj (wcons _ he) (eq_trans_obj (binary_congr_right .mul C2 _ _ hz) (weak0 (mul_zero_obj C2)))
      exact Derives.notE (wcons _ (wcons _ hn)) ht
    exact eq_trans_obj (walk_congr y _ p b T a C he) (walk_digit v p b T a C false hv (wcons _ hc))
  · have he:Derives (.eq y (digitT true v)::Γ) (.eq y (digitT true v)):=Derives.hyp (by simp)
    exact eq_trans_obj (walk_congr y _ p b T a C he) (walk_digit v p b T a C true trivial (wcons _ hc))

#print axioms walk_zero
#print axioms walk_digit
#print axioms walk_half
end
end
end G2188Walk
