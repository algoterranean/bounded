import SubPA2517
import TwoSortedProof
namespace ATG.PAResearch.L2517
open PNP.Meta.PA ATG.TwoSorted

def numericStrings : Model where
  Num := Nat
  Str := Nat
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  length := lenNum
  le := Nat.le
  bit := fun i z=>z.testBit i=true

def liftMap (s : TS) : TS := fun i=>liftT (s i)
def lift2 (s : TS) : TS := liftMap (liftMap s)

theorem env_liftMap (ρ : Nat→Nat) (s : TS) (x : Nat) :
    env (pushE x ρ) (liftMap s)=env ρ s := by
  funext i
  exact liftT_evalE x ρ (s i)

theorem env_lift2 (ρ : Nat→Nat) (s : TS) (x y : Nat) :
    env (pushE y (pushE x ρ)) (lift2 s)=env ρ s := by
  rw [lift2,env_liftMap,env_liftMap]

def termD (n s : TS) : NTerm → PATerm → DFormula
  | .var i,z=>.eq z (n i)
  | .zero,z=>.eq z .zero
  | .one,z=>.eq z (.succ .zero)
  | .length j,z=>lenD (s j) z
  | .add a b,z=>.ex (.ex (dand (dand
      (termD (lift2 n) (lift2 s) a (.var 1))
      (termD (lift2 n) (lift2 s) b (.var 0)))
      (.eq (liftT (liftT z)) (.add (.var 1) (.var 0)))))
  | .mul a b,z=>.ex (.ex (dand (dand
      (termD (lift2 n) (lift2 s) a (.var 1))
      (termD (lift2 n) (lift2 s) b (.var 0)))
      (.eq (liftT (liftT z)) (.mul (.var 1) (.var 0)))))

theorem termD_exact (t : NTerm) (n s : TS) (z : PATerm) (ρ : Nat→Nat) :
    (termD n s t z).evalE ρ ↔ z.evalE ρ=evalTerm numericStrings (env ρ n) (env ρ s) t := by
  induction t generalizing n s z ρ with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | length i => exact lenD_eval _ _ _
  | add a b ia ib =>
    change (∃ x y, (dand (dand _ _) _).evalE (pushE y (pushE x ρ))) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm numericStrings (env ρ n) (env ρ s) a at hx
      change y=evalTerm numericStrings (env ρ n) (env ρ s) b at hy
      change (liftT (liftT z)).evalE (pushE y (pushE x ρ))=x+y at hz
      rw [liftT_evalE,liftT_evalE,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) a,
        evalTerm numericStrings (env ρ n) (env ρ s) b,?_⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change (liftT (liftT z)).evalE (pushE _ (pushE _ ρ))=_+_
      rwa [liftT_evalE,liftT_evalE]
  | mul a b ia ib =>
    change (∃ x y, (dand (dand _ _) _).evalE (pushE y (pushE x ρ))) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm numericStrings (env ρ n) (env ρ s) a at hx
      change y=evalTerm numericStrings (env ρ n) (env ρ s) b at hy
      change (liftT (liftT z)).evalE (pushE y (pushE x ρ))=x*y at hz
      rw [liftT_evalE,liftT_evalE,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) a,
        evalTerm numericStrings (env ρ n) (env ρ s) b,?_⟩
      rw [dand_evalE,dand_evalE,ia,ib,env_lift2,env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change (liftT (liftT z)).evalE (pushE _ (pushE _ ρ))=_*_
      rwa [liftT_evalE,liftT_evalE]

def cmpD (n s : TS) (a b : NTerm) (le : Bool) : DFormula :=
  .ex (.ex (dand (dand (termD (lift2 n) (lift2 s) a (.var 1))
    (termD (lift2 n) (lift2 s) b (.var 0)))
    (if le then dle (.var 1) (.var 0) else .eq (.var 1) (.var 0))))

theorem cmpD_exact (n s : TS) (a b : NTerm) (le : Bool) (ρ : Nat→Nat) :
    (cmpD n s a b le).evalE ρ ↔
      if le then Nat.le (evalTerm numericStrings (env ρ n) (env ρ s) a) (evalTerm numericStrings (env ρ n) (env ρ s) b)
      else evalTerm numericStrings (env ρ n) (env ρ s) a=evalTerm numericStrings (env ρ n) (env ρ s) b := by
  change (∃ x y, (dand (dand _ _) _).evalE (pushE y (pushE x ρ))) ↔ _
  constructor
  · rintro ⟨x,y,h⟩
    rw [dand_evalE,dand_evalE,termD_exact,termD_exact,env_lift2,env_lift2] at h
    obtain ⟨⟨hx,hy⟩,hr⟩:=h
    change x=evalTerm numericStrings (env ρ n) (env ρ s) a at hx
    change y=evalTerm numericStrings (env ρ n) (env ρ s) b at hy
    subst x; subst y
    cases le <;> simp [DFormula.evalE,dle_evalE,PATerm.evalE,pushE] at hr ⊢ <;> exact hr
  · intro h
    refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) a,evalTerm numericStrings (env ρ n) (env ρ s) b,?_⟩
    rw [dand_evalE,dand_evalE,termD_exact,termD_exact,env_lift2,env_lift2]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    cases le <;> simp [DFormula.evalE,dle_evalE,PATerm.evalE,pushE] at h ⊢ <;> exact h

def numBoundD (n s : TS) (t : NTerm) : DFormula :=
  cmpD (under n) (liftMap s) (.var 0) (renameTerm Nat.succ id t) true

theorem numBoundD_exact (n s : TS) (t : NTerm) (ρ : Nat→Nat) (x : Nat) :
    (numBoundD n s t).evalE (pushE x ρ) ↔ Nat.le x (evalTerm numericStrings (env ρ n) (env ρ s) t) := by
  unfold numBoundD
  rw [cmpD_exact,env_under,env_liftMap,eval_renameTerm]
  rfl

def boundedD (n s : TS) : Formula→DFormula
  | .falsum=>.eq .zero (.succ .zero)
  | .truth=>.eq .zero .zero
  | .eq a b=>cmpD n s a b false
  | .strEq i j=>.eq (s i) (s j)
  | .le a b=>cmpD n s a b true
  | .bit t j=>.ex (dand (termD (liftMap n) (liftMap s) t (.var 0))
      (bitD (liftT (s j)) (.var 0)))
  | .not f=>.neg (boundedD n s f)
  | .and f g=>dand (boundedD n s f) (boundedD n s g)
  | .or f g=>dor (boundedD n s f) (boundedD n s g)
  | .implies f g=>.imp (boundedD n s f) (boundedD n s g)
  | .allLE t f=>.all (.imp (numBoundD n s t) (boundedD (under n) (liftMap s) f))
  | .someLE t f=>.ex (dand (numBoundD n s t) (boundedD (under n) (liftMap s) f))

theorem boundedD_exact (p : Formula) (n s : TS) (ρ : Nat→Nat) :
    (boundedD n s p).evalE ρ ↔ Eval numericStrings (env ρ n) (env ρ s) p := by
  induction p generalizing n s ρ with
  | falsum => change (0=(1:Nat)) ↔ False; decide
  | truth => change (0=(0:Nat)) ↔ True; decide
  | eq a b => exact cmpD_exact _ _ _ _ false _
  | le a b => exact cmpD_exact _ _ _ _ true _
  | strEq i j => rfl
  | bit t j =>
    change (∃ x, (dand _ _).evalE (pushE x ρ)) ↔ _
    constructor
    · rintro ⟨x,h⟩
      rw [dand_evalE,termD_exact,env_liftMap,env_liftMap,bitD_eval] at h
      obtain ⟨hx,hb⟩:=h
      change x=evalTerm numericStrings (env ρ n) (env ρ s) t at hx
      change ((liftT (s j)).evalE (pushE x ρ)).testBit x=true at hb
      rw [liftT_evalE,hx] at hb
      exact hb
    · intro h
      refine ⟨evalTerm numericStrings (env ρ n) (env ρ s) t,?_⟩
      rw [dand_evalE,termD_exact,env_liftMap,env_liftMap,bitD_eval]
      refine ⟨rfl,?_⟩
      change ((liftT (s j)).evalE (pushE _ ρ)).testBit _=true
      rwa [liftT_evalE]
  | not p ih => simp [boundedD,DFormula.evalE,Eval,ih]
  | and p q ih jh => simp [boundedD,dand_evalE,Eval,ih,jh]
  | or p q ih jh => simp [boundedD,dor_evalE,Eval,ih,jh]
  | implies p q ih jh => simp [boundedD,DFormula.evalE,Eval,ih,jh]
  | allLE t p ih =>
    simp only [boundedD,DFormula.evalE,numBoundD_exact,ih,env_under,env_liftMap]
    rfl
  | someLE t p ih =>
    change (∃ x, (dand _ _).evalE (pushE x ρ)) ↔ _
    simp only [dand_evalE,numBoundD_exact,ih,env_under,env_liftMap]
    rfl

open FullFormula

def fullD (n s : TS) : FullFormula→DFormula
  | .bounded f=>boundedD n s f
  | .falsum=>.eq .zero (.succ .zero)
  | .truth=>.eq .zero .zero
  | .and f g=>dand (fullD n s f) (fullD n s g)
  | .or f g=>dor (fullD n s f) (fullD n s g)
  | .implies f g=>.imp (fullD n s f) (fullD n s g)
  | .not f=>.neg (fullD n s f)
  | .allN f=>.all (fullD (under n) (liftMap s) f)
  | .someN f=>.ex (fullD (under n) (liftMap s) f)
  | .allS f=>.all (fullD (liftMap n) (under s) f)
  | .someS f=>.ex (fullD (liftMap n) (under s) f)

theorem fullD_exact (p : FullFormula) (n s : TS) (ρ : Nat→Nat) :
    (fullD n s p).evalE ρ ↔ Holds numericStrings (env ρ n) (env ρ s) p := by
  induction p generalizing n s ρ with
  | bounded p => exact boundedD_exact _ _ _ _
  | truth => change (0=(0:Nat)) ↔ True; decide
  | falsum => change (0=(1:Nat)) ↔ False; decide
  | not p ih => simp [fullD,DFormula.evalE,Holds,ih]
  | and p q ih jh => simp [fullD,dand_evalE,Holds,ih,jh]
  | or p q ih jh => simp [fullD,dor_evalE,Holds,ih,jh]
  | implies p q ih jh => simp [fullD,DFormula.evalE,Holds,ih,jh]
  | allN p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl
  | someN p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl
  | allS p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl
  | someS p ih =>
    simp only [fullD,DFormula.evalE,ih,env_under,env_liftMap]
    rfl

#print axioms termD_exact
#print axioms boundedD_exact
#print axioms fullD_exact
end ATG.PAResearch.L2517
