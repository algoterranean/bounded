import GeoCutPVResidual1100

/-! Small literal proof combinators: composition, notation-cap axiom,
    and equality transport. They do not appeal to standard semantics. -/
namespace ATG.GeoCutPVLiteralBounds1100
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVDefiningAxioms ATG.BinaryPVIteration
open ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVSum1099 ATG.GeoCutPVCost1099
open ATG.GeoCutPVInternalCaps1100 ATG.GeoCutPVNeighbor1099
noncomputable section
set_option maxHeartbeats 3000000

theorem subst_plug_weaken {n:Nat}(t:Term n):(a:Term n)→substTerm (plug t) (weaken a)=a
  | .var i=>rfl
  | .app f ts=>by
    change Term.app f (fun j=>substTerm (plug t) (renameTerm Fin.succ (ts j)))=Term.app f ts
    congr 1; funext j; exact subst_plug_weaken t (ts j)

theorem subst_id {n:Nat}:(a:Term n)→substTerm (Term.var:Sub n n) a=a
  | .var _=>rfl
  | .app f ts=>by
    change Term.app f (fun j=>substTerm Term.var (ts j))=Term.app f ts
    congr 1; funext j; exact subst_id (ts j)

theorem instantiate_le_left {n:Nat}(a t:Term n):
    instanceOf (.le (.var 0) (weaken a)) t = .le t a:=by
  change Form.le t (substTerm (plug t) (weaken a))=Form.le t a
  rw [subst_plug_weaken]

theorem instantiate_le_right {n:Nat}(a t:Term n):
    instanceOf (.le (weaken a) (.var 0)) t = .le a t:=by
  change Form.le (substTerm (plug t) (weaken a)) t=Form.le a t
  rw [subst_plug_weaken]

theorem instantiate_eq_left {n:Nat}(a t:Term n):
    instanceOf (.eq (.var 0) (weaken a)) t=.eq t a:=by
  change Form.eq t (substTerm (plug t) (weaken a))=Form.eq t a
  rw [subst_plug_weaken]

theorem eq_symmD {n:Nat}{Γ:List (Form n)}{a b:Term n}(d:Derives Γ (.eq a b)):
    Derives Γ (.eq b a):=by
  have da:Derives Γ (instanceOf (.eq (.var 0) (weaken a)) a):=by
    rw [instantiate_eq_left]; exact .eqRefl a
  have db:=Derives.eqReplace (.eq (.var 0) (weaken a)) a b d da
  rwa [instantiate_eq_left] at db

theorem le_leftD {n:Nat}{Γ:List (Form n)}{a b c:Term n}(d:Derives Γ (.eq a b))(h:Derives Γ (.le b c)):
    Derives Γ (.le a c):=by
  have hh:Derives Γ (instanceOf (.le (.var 0) (weaken c)) b):=by rw [instantiate_le_left]; exact h
  have h2:=Derives.eqReplace (.le (.var 0) (weaken c)) b a (eq_symmD d) hh
  rwa [instantiate_le_left] at h2

theorem le_rightD {n:Nat}{Γ:List (Form n)}{a b c:Term n}(d:Derives Γ (.eq b c))(h:Derives Γ (.le a b)):
    Derives Γ (.le a c):=by
  have hh:Derives Γ (instanceOf (.le (weaken a) (.var 0)) b):=by rw [instantiate_le_right]; exact h
  have h2:=Derives.eqReplace (.le (weaken a) (.var 0)) b c d hh
  rwa [instantiate_le_right] at h2

theorem composeD {n m:Nat}(t:Term n)(σ:Sub n m):
    Derives [] (.eq (.app (.compose t) σ) (substTerm σ t)):=by
  have h:Derives ([]:List (Form n)) (.eq (.app (.compose t) Term.var) t):=.ax (.term t)
  exact .sub σ h

theorem notationBoundD {n m:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(σ:Sub (n+1) m):
    Derives [] (.le (.app (.notation g h0 h1 b) σ) (.app b σ)):=by
  let f:=Code.notation g h0 h1 b
  let p:ATG.BinaryPVOpenInduction.OpenFormula (n+1):=.le (appY f (yVar n)) (appY b (yVar n))
  have hp:p∈notationAxioms g h0 h1 b:=by simp [p,f,notationAxioms]
  have hd:Derives ([]:List (Form (n+1))) (embedOpen p):=.ax (.notation g h0 h1 b p hp)
  have hsubst:subst σ (embedOpen p)=Form.le (.app f σ) (.app b σ):=by
    change Form.le (.app f (fun j=>substTerm σ (Fin.cases (yVar n) (xVars n) j)))
      (.app b (fun j=>substTerm σ (Fin.cases (yVar n) (xVars n) j)))=_
    have he:(fun j=>substTerm σ (Fin.cases (yVar n) (xVars n) j))=σ:=by
      funext j; cases j using Fin.cases <;> rfl
    rw [he]
  have hnew:=Derives.sub σ hd
  rwa [hsubst] at hnew

/-- Actual syntactic bound of the formed guarded summation term. -/
theorem sumBoundD {n:Nat}(f:Term (n+1))(c b q:Term n):Derives [] (.le (sumT f c b q) q):=by
  let σ:Sub (n+3) n:=Fin.cases c (Fin.cases b (Fin.cases q Term.var))
  let bound:Code (n+3):=.compose (.var 2)
  have hd:=notationBoundD (.compose z) (stepCode (sumStepG (.compose f)))
    (stepCode (sumStepG (.compose f))) bound σ
  change Derives [] (.le (sumT f c b q) (.app bound σ)) at hd
  have hq:Derives [] (.eq (.app bound σ) q):=composeD (.var 2) σ
  exact le_rightD hq hd

theorem costBoundD : Derives ([]:List (Form 4))
    (.le (.app costCode Term.var) (costBoundT (.var 1) (.var 2))) :=by
  let t:Term 4:=sumT costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2))
  have hd:=composeD t (Term.var:Sub 4 4)
  have hsub:substTerm (Term.var:Sub 4 4) t=t:=subst_id t
  rw [hsub] at hd
  exact le_leftD hd (sumBoundD _ _ _ _)

#print axioms sumBoundD
#print axioms costBoundD
end
end ATG.GeoCutPVLiteralBounds1100

namespace ATG.GeoCutPVLiteralCaps1100
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVIteration ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVCost1099
open ATG.GeoCutPVInternalCaps1100 ATG.GeoCutPVNeighbor1099 ATG.GeoCutPVLiteralBounds1100
noncomputable section
set_option maxHeartbeats 3000000

theorem subst_z {n m:Nat}(σ:Sub n m):substTerm σ z=z:=by
  change Term.app Code.zero (fun j=>substTerm σ (Fin.elim0 j))=Term.app Code.zero Fin.elim0
  congr 1; funext j; exact Fin.elim0 j

theorem subst_succ {n m:Nat}(σ:Sub n m)(t:Term n):substTerm σ (succ t)=succ (substTerm σ t):=rfl

theorem subst_one {n m:Nat}(σ:Sub n m):substTerm σ one=one:=by unfold one; rw [subst_succ,subst_z]

theorem subst_mul {n m:Nat}(σ:Sub n m)(a b:Term n):substTerm σ (mul a b)=mul (substTerm σ a) (substTerm σ b):=by
  change Term.app Code.mul _=Term.app Code.mul _
  congr 1; funext j; fin_cases j <;> rfl

theorem subst_sh {n m:Nat}(σ:Sub n m)(a b:Term n):substTerm σ (sh a b)=sh (substTerm σ a) (substTerm σ b):=by
  change Term.app Code.smash _=Term.app Code.smash _
  congr 1; funext j; fin_cases j <;> rfl

def perm4 : Sub 4 4:=![.var 3,.var 2,.var 1,.var 0]

theorem weaken_B : weaken candidateBound=sh (.var 1) (one:Term 4):=by
  unfold weaken candidateBound one succ z sh
  change Term.app Code.smash _=Term.app Code.smash _
  congr 1; funext i; fin_cases i
  · rfl
  · change Term.app Code.succ _=Term.app Code.succ _
    congr 1; funext j
    change Term.app Code.zero _=Term.app Code.zero _
    congr 1; funext k; exact Fin.elim0 k

theorem weaken_U : weaken valueBound=costBoundT (.var 2) (.var 1):=by
  unfold weaken valueBound costBoundT succ mul
  change Term.app Code.mul _=Term.app Code.mul _
  congr 1; funext i; fin_cases i
  · change Term.app Code.succ _=Term.app Code.succ _
    congr 1; funext j
    change Term.app Code.mul _=Term.app Code.mul _
    congr 1; funext k; fin_cases k <;> rfl
  · rfl

theorem reorderBoundD (p:Code 4)(b:Term 4)(h:Derives [] (.le (.app p Term.var) b)):
    Derives [] (.le (candidateTerm (reorder p)) (substTerm perm4 b)):=by
  have hd:=Derives.sub perm4 h
  change Derives [] (.le (.app p perm4) (substTerm perm4 b)) at hd
  have hr:Derives [] (.eq (candidateTerm (reorder p)) (.app p perm4)):=.ax (.term (.app p perm4))
  exact le_leftD hr hd

theorem costLaw_derived : Derives [] costLaw:=by
  apply Derives.allI
  apply Derives.impI
  apply Derives.weak (Γ:=[]) (by simp)
  have h:=reorderBoundD costCode (costBoundT (.var 1) (.var 2)) costBoundD
  have he:substTerm perm4 (costBoundT (.var 1) (.var 2))=weaken valueBound:=by
    rw [weaken_U]
    unfold costBoundT
    rw [subst_mul,subst_succ,subst_succ,subst_mul]
    rfl
  rwa [he] at h

theorem cappedNotationD (g:Code 4)(h0 h1:Code 6)(clock:Term 4):
    Derives [] (.le (.app (.notation g h0 h1 (.compose (sh (.var 3) one))) ![clock,.var 0,.var 1,.var 2,.var 3]) (sh (.var 2) one)):=by
  let σ:Sub 5 4:=![clock,.var 0,.var 1,.var 2,.var 3]
  let b:Code 5:=.compose (sh (.var 3) one)
  have hb:=notationBoundD g h0 h1 b σ
  have he:=composeD (sh (.var 3) one) σ
  change Derives [] (.eq (.app b σ) (substTerm σ (sh (.var 3) one))) at he
  rw [subst_sh,subst_one] at he
  exact le_rightD he hb

theorem tightNextCapD : Derives ([]:List (Form 4)) (.le (.app tightNextCode Term.var) (sh (.var 2) one)):=by
  have he:Derives [] (.eq (.app tightNextCode Term.var) (.app tightNextLoop ![.var 2,.var 0,.var 1,.var 2,.var 3])):=.ax (.term _)
  exact le_leftD he (cappedNotationD (.compose (.var 3)) (stepCode bestStep) (stepCode bestStep) (.var 2))

theorem cappedLiftCapD : Derives ([]:List (Form 4)) (.le (.app cappedLiftCode Term.var) (sh (.var 2) one)):=by
  have he:Derives [] (.eq (.app cappedLiftCode Term.var) (.app cappedLiftLoop ![z,.var 0,.var 1,.var 2,.var 3])):=.ax (.term _)
  exact le_leftD he (cappedNotationD liftCode (.compose (.var 0)) (.compose (.var 0)) z)

theorem tightBoundD : Derives ([]:List (Form 4)) (.le (candidateTerm Ntight) (weaken candidateBound)):=by
  have h:=reorderBoundD tightNextCode (sh (.var 2) one) tightNextCapD
  have he:substTerm perm4 (sh (.var 2) one)=weaken candidateBound:=by rw [weaken_B,subst_sh,subst_one]; rfl
  rwa [he] at h

theorem liftBoundD : Derives ([]:List (Form 4)) (.le (candidateTerm Lcap) (weaken candidateBound)):=by
  have h:=reorderBoundD cappedLiftCode (sh (.var 2) one) cappedLiftCapD
  have he:substTerm perm4 (sh (.var 2) one)=weaken candidateBound:=by rw [weaken_B,subst_sh,subst_one]; rfl
  rwa [he] at h

#print axioms costLaw_derived
#print axioms tightBoundD
#print axioms liftBoundD
end
end ATG.GeoCutPVLiteralCaps1100
