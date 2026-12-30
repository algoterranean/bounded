import ActualBinary2557
namespace ATG.PAResearch.L2565
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2557
open ATG.BinaryPVFormation ATG.BinaryPVFOL
open Arithmetic (feval teval push)
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "B0" => actualBinary A P

abbrev Terms (n:Nat):=Fin n→PATerm

def actualEnv {n:Nat} (ρ:A.Env) (s:Terms n):Fin n→A.α := fun j=>teval A ρ (s j)
def liftFin {n:Nat} (s:Terms n):Terms n := fun j=>liftT (s j)
def bindFin {n:Nat} (s:Terms n):Terms (n+1) := Fin.cases (.var 0) (liftFin s)

theorem env_liftFin {n:Nat} (ρ:A.Env) (s:Terms n) (x:A.α):
    actualEnv A (push x ρ) (liftFin s)=actualEnv A ρ s := by
  funext j;exact Arithmetic.liftT_eval A x ρ (s j)

theorem env_bindFin {n:Nat} (ρ:A.Env) (s:Terms n) (x:A.α):
    actualEnv A (push x ρ) (bindFin s)=extend x (actualEnv A ρ s) := by
  funext j
  cases j using Fin.cases
  · rfl
  · exact Arithmetic.liftT_eval A x ρ (s _)

noncomputable def cmpB {n:Nat} (s:Terms n) (t u:Term n) (isle:Bool) : DFormula :=
  .ex (.ex (dand (dand
    (call A (formedTerm A P t) (.var 1) (liftFin (liftFin s)))
    (call A (formedTerm A P u) (.var 0) (liftFin (liftFin s))))
    (if isle then dle (.var 1) (.var 0) else .eq (.var 1) (.var 0))))

noncomputable def binaryD : {n:Nat}→Terms n→Form n→DFormula
  | _,_,.falsum=>.neg (.eq .zero .zero)
  | _,s,.eq t u=>cmpB A P s t u false
  | _,s,.le t u=>cmpB A P s t u true
  | _,s,.imp p q=>.imp (binaryD s p) (binaryD s q)
  | _,s,.and p q=>dand (binaryD s p) (binaryD s q)
  | _,s,.or p q=>dor (binaryD s p) (binaryD s q)
  | _,s,.not p=>.neg (binaryD s p)
  | _,s,.all p=>.all (binaryD (bindFin s) p)
  | _,s,.some p=>.ex (binaryD (bindFin s) p)

theorem cmpB_eval {n:Nat} (s:Terms n) (t u:Term n) (isle:Bool) (ρ:A.Env) :
    feval A ρ (cmpB A P s t u isle) ↔
      if isle then leP A (value B0 t (actualEnv A ρ s)) (value B0 u (actualEnv A ρ s))
      else value B0 t (actualEnv A ρ s)=value B0 u (actualEnv A ρ s) := by
  unfold cmpB
  change (∃x y,feval A (push y (push x ρ)) (dand _ _))↔_
  constructor
  · rintro ⟨x,y,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,call_eval A,call_eval A,←formed_term_value A P,←formed_term_value A P] at h
    change ((x=value B0 t (actualEnv A (push y (push x ρ)) (liftFin (liftFin s)))∧
      y=value B0 u (actualEnv A (push y (push x ρ)) (liftFin (liftFin s))))∧ _) at h
    rw [env_liftFin,env_liftFin] at h
    rcases h with ⟨⟨rfl,rfl⟩,h⟩
    cases isle <;> simp [Arithmetic.feval,dle_eval_pure,Arithmetic.teval,Arithmetic.push] at h ⊢ <;> exact h
  · intro h
    refine ⟨value B0 t (actualEnv A ρ s),value B0 u (actualEnv A ρ s),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,call_eval A,call_eval A,←formed_term_value A P,←formed_term_value A P]
    change ((value B0 t (actualEnv A ρ s) =
      value B0 t (actualEnv A (push (value B0 u (actualEnv A ρ s)) (push (value B0 t (actualEnv A ρ s)) ρ)) (liftFin (liftFin s)))) ∧
      (value B0 u (actualEnv A ρ s) =
      value B0 u (actualEnv A (push (value B0 u (actualEnv A ρ s)) (push (value B0 t (actualEnv A ρ s)) ρ)) (liftFin (liftFin s)))))∧_
    rw [env_liftFin,env_liftFin]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    cases isle <;> simp [Arithmetic.feval,dle_eval_pure,Arithmetic.teval,Arithmetic.push] at h ⊢ <;> exact h

theorem binaryD_eval {n:Nat} (p:Form n) (s:Terms n) (ρ:A.Env) :
    feval A ρ (binaryD A P s p) ↔ Holds B0 (actualEnv A ρ s) p := by
  induction p generalizing ρ with
  | falsum=>simp [binaryD,Arithmetic.feval,Arithmetic.teval,Holds]
  | eq t u=>exact cmpB_eval A P s t u false ρ
  | le t u=>exact cmpB_eval A P s t u true ρ
  | imp p q hp hq=>simp only [binaryD,Arithmetic.feval,Holds,hp,hq]
  | and p q hp hq=>simp only [binaryD,Arithmetic.dand_eval,Holds,hp,hq]
  | or p q hp hq=>simp only [binaryD,Arithmetic.dor_eval,Holds,hp,hq]
  | not p hp=>simp only [binaryD,Arithmetic.feval,Holds,hp]
  | all p hp=>
    change (∀x,feval A (push x ρ) (binaryD A P (bindFin s) p))↔
      ∀x,Holds B0 (extend x (actualEnv A ρ s)) p
    simp only [hp,env_bindFin]
    rfl
  | some p hp=>
    change (∃x,feval A (push x ρ) (binaryD A P (bindFin s) p))↔
      ∃x,Holds B0 (extend x (actualEnv A ρ s)) p
    simp only [hp,env_bindFin]
    rfl

-- Full binary first-order induction, not merely sharp/open.
theorem binary_induction {n:Nat} (p:Form (n+1)) (x:Fin n→A.α)
    (h0:Holds B0 (extend A.zero x) p)
    (hs:∀y,Holds B0 (extend y x) p→Holds B0 (extend (A.succ y) x) p) :
    ∀y,Holds B0 (extend y x) p := by
  let ρ:A.Env:=fun i=>if h:i<n then x ⟨i,h⟩ else A.zero
  let s:Terms (n+1):=fun j=>.var j.val
  have he (y:A.α):actualEnv A (push y ρ) s=extend y x:=by
    funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>simp [actualEnv,s,Arithmetic.teval,Arithmetic.push,extend,ρ,j.isLt]
  have hbase:feval A (push A.zero ρ) (binaryD A P s p):=(binaryD_eval A P p s _).mpr ((he A.zero).symm ▸ h0)
  have hstep (y:A.α) (hy:feval A (push y ρ) (binaryD A P s p)):
      feval A (push (A.succ y) ρ) (binaryD A P s p) := by
    apply (binaryD_eval A P p s _).mpr
    rw [he]
    apply hs
    have h:=(binaryD_eval A P p s _).mp hy
    rwa [he] at h
  intro y
  have h:=(binaryD_eval A P p s _).mp ((C0).induction (binaryD A P s p) ρ hbase hstep y)
  rwa [he] at h

theorem binary_strong_induction {n:Nat} (p:Form (n+1)) (x:Fin n→A.α)
    (hs:∀y,(∀z,ltP A z y→Holds B0 (extend z x) p)→Holds B0 (extend y x) p) :
    ∀y,Holds B0 (extend y x) p := by
  let ρ:A.Env:=fun i=>if h:i<n then x ⟨i,h⟩ else A.zero
  let s:Terms (n+1):=fun j=>.var j.val
  have he (y:A.α):actualEnv A (push y ρ) s=extend y x:=by
    funext j; cases j using Fin.cases with
    | zero=>rfl
    | succ j=>simp [actualEnv,s,Arithmetic.teval,Arithmetic.push,extend,ρ,j.isLt]
  have step (k:A.α) (h:∀j,ltP A j k→feval E (push j ρ) (binaryD A P s p)):
      feval E (push k ρ) (binaryD A P s p) := by
    rw [feval_expanded A C0,binaryD_eval A P]
    change Holds B0 (actualEnv A (push k ρ) s) p
    rw [he k]
    apply hs
    intro j hj
    have hh:=h j hj
    rw [feval_expanded A C0,binaryD_eval A P] at hh
    change Holds B0 (actualEnv A (push j ρ) s) p at hh
    rwa [he j] at hh
  intro y
  have h:=strong_literal_induction A P (binaryD A P s p) ρ step y
  rw [feval_expanded A C0,binaryD_eval A P] at h
  change Holds B0 (actualEnv A (push y ρ) s) p at h
  rwa [he y] at h

#print axioms binaryD_eval
#print axioms binary_induction
#print axioms binary_strong_induction
end ATG.PAResearch.L2565
