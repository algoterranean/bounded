import GeoCutPVPLS1099

/-! Internal arithmetic of the precise formed cut code. Unlike standard
    computation lemmas, all results here hold in every model of the
    actual named binary PV axioms. Seed/reorder also have literal proof
    objects in the repository's calculus. -/
namespace ATG.GeoCutPVInternalCore1100
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVDefiningAxioms ATG.BinaryPVIteration
open ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVCost1099 ATG.GeoCutPVSum1099
open ATG.GeoCutPVVerify1099
noncomputable section
set_option maxHeartbeats 3000000

def AxModel (M:Structure):Prop:=∀ {n:Nat}(p:Form n),Ax p→∀ x:Env M n,Holds M x p

theorem model_compose (M:Structure)(h:AxModel M){n:Nat}(t:Term n)(x:Env M n):
    M.func (.compose t) x=value M t x:=h _ (.term t) x

theorem model_zero_le (M:Structure)(h:AxModel M)(a:M.Carrier):
    M.le (M.func .zero Fin.elim0) a:=by
  have ha:=h _ (.base (.le z x) (by simp [basic12])) ![a,a]
  change M.le (value M (z:Term 2) (![a,a])) a at ha
  have hz:value M (z:Term 2) ![a,a]=M.func .zero Fin.elim0:=by
    change M.func .zero _=_
    congr 1; funext i; exact Fin.elim0 i
  rwa [hz] at ha

theorem model_notation_bound (M:Structure)(h:AxModel M){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(x:Env M (n+1)):
    M.le (M.func (.notation g h0 h1 b) x) (M.func b x):=by
  let f:=Code.notation g h0 h1 b
  let p:ATG.BinaryPVOpenInduction.OpenFormula (n+1):=.le (appY f (yVar n)) (appY b (yVar n))
  have hp:p∈notationAxioms g h0 h1 b:=by simp [p,f,notationAxioms]
  have hh:=h _ (.notation g h0 h1 b p hp) x
  change M.le (M.func f (fun j=>value M (Fin.cases (yVar n) (xVars n) j) x))
    (M.func b (fun j=>value M (Fin.cases (yVar n) (xVars n) j) x)) at hh
  have he:(fun j=>value M (Fin.cases (yVar n) (xVars n) j) x)=x:=by
    funext j; cases j using Fin.cases <;> rfl
  rwa [he] at hh

/-- The genuine guarded sum has its bound in every axiom model;
    no representation of a standard integer or arithmetic induction is used. -/
theorem model_sum_bound (M:Structure)(h:AxModel M){n:Nat}(f:Term (n+1))(c b q:Term n)(x:Env M n):
    M.le (value M (sumT f c b q) x) (value M q x):=by
  let ts:Fin (n+3)→Term n:=Fin.cases c (Fin.cases b (Fin.cases q Term.var))
  let y:Env M (n+3):=fun i=>value M (ts i) x
  have HB:=model_notation_bound M h (.compose z) (stepCode (sumStepG (.compose f)))
      (stepCode (sumStepG (.compose f))) (.compose (.var 2)) y
  rw [model_compose M h] at HB
  change M.le (M.func (sumCodeG (.compose f)) y) (value M q x) at HB
  exact HB

theorem seed_model (M:Structure)(h:AxModel M)(x:Env M 3):Holds M x seedLaw:=by
  change M.le (value M z x) (value M candidateBound x)
  have hz:value M z x=M.func .zero Fin.elim0:=by
    change M.func .zero _=_; congr 1; funext i; exact Fin.elim0 i
  rw [hz]; exact model_zero_le M h (value M candidateBound x)

theorem reorder_model (M:Structure)(h:AxModel M)(x:Env M 3):Holds M x reorderLaw:=by
  intro s
  change M.func R (extend s x)=value M (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) (extend s x)
  exact model_compose M h _ _

theorem cost_model_unconditional (M:Structure)(h:AxModel M)(x:Env M 3)(s:M.Carrier):
    M.le (M.func C (extend s x)) (value M valueBound x):=by
  let q:=x 2
  let n:=x 1
  let a:=x 0
  have h1:M.func C (extend s x)=M.func costCode ![q,n,a,s]:=by
    calc
      _=value M (.app costCode ![.var 3,.var 2,.var 1,.var 0]) (extend s x):=model_compose M h _ _
      _=M.func costCode ![q,n,a,s]:=by
        change M.func costCode _=_
        congr 1; funext i; fin_cases i <;> rfl
  rw [h1]
  change M.le (M.func (.compose (sumT costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2)))) ![q,n,a,s]) (value M valueBound x)
  rw [model_compose M h]
  have hBound:value M (costBoundT (.var 1) (.var 2)) ![q,n,a,s]=value M valueBound x:=by
    simp only [valueBound,costBoundT,succ,mul,value]
    congr 1; funext i; fin_cases i
    · change M.func .succ _=M.func .succ _
      congr 1; funext j; fin_cases j
      change M.func .mul _=M.func .mul _
      congr 1; funext k; fin_cases k <;> rfl
    · change M.func .succ _=M.func .succ _
      congr 1
  rw [←hBound]
  exact model_sum_bound M h costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2)) ![q,n,a,s]

theorem cost_model (M:Structure)(h:AxModel M)(x:Env M 3):Holds M x costLaw:=by
  intro s hs
  change M.le (M.func C (extend s x)) (value M (weaken valueBound) (extend s x))
  rw [value_weaken]; exact cost_model_unconditional M h x s

/-- Literal derivations of the seed and reorder laws in the actual calculus. -/
theorem seed_derived : Derives [] seedLaw:=by
  have h:Derives ([]:List (Form 2)) (.le z x):=.ax (.base (.le z x) (by simp [basic12]))
  let σ:Sub 2 3:=![candidateBound,z]
  have he:subst σ (.le z x)=seedLaw:=by
    have hz:substTerm σ (z:Term 2)=(z:Term 3):=by
      change Term.app Code.zero (fun j=>substTerm σ (Fin.elim0 j))=Term.app Code.zero Fin.elim0
      congr 1; funext j; exact Fin.elim0 j
    change Form.le (substTerm σ z) (substTerm σ x)=Form.le z candidateBound
    rw [hz]; rfl
  have hd:=Derives.sub σ h
  rw [he] at hd
  exact hd

theorem reorder_derived : Derives [] reorderLaw:=by
  apply Derives.allI
  exact .ax (.term (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]))

#print axioms seed_derived
#print axioms reorder_derived
#print axioms cost_model
end
end ATG.GeoCutPVInternalCore1100
