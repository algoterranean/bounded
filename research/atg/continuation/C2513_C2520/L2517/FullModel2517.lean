import MarkedModel2517
namespace ATG.PAResearch.L2517
open PNP.Meta.PA
open ATG.TwoSorted
open Arithmetic (teval feval envT)
variable (A : Arithmetic)

def LengthRel (Q : Half A) (z k : A.α) : Prop :=
  (z=A.zero∧k=A.zero) ∨ ∃ i,k=A.succ i∧divRel A Q z i (oneA A)

def BitRel (Q : Half A) (z i : A.α) : Prop :=
  ∃ y,divRel A Q z i y ∧ A.rem y (twoA A)=oneA A

theorem lenD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) (z k : PATerm) :
    feval A ρ (lenD z k)↔LengthRel A Q (teval A ρ z) (teval A ρ k) := by
  unfold lenD LengthRel
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval]
  change ((teval A ρ z=A.zero∧teval A ρ k=A.zero)∨∃ i,
    feval A (Arithmetic.push i ρ) (dand _ _))↔_
  constructor
  · rintro (h|⟨i,h⟩)
    · exact Or.inl h
    · right
      rw [Arithmetic.dand_eval,Arithmetic.substF_eval,markedLengthD_internal A H Q] at h
      have h1:=h.1
      have h2:=h.2
      change teval A (Arithmetic.push i ρ) (liftT k)=A.succ i at h1
      change divRel A Q (teval A (Arithmetic.push i ρ) (liftT z)) i (oneA A) at h2
      rw [Arithmetic.liftT_eval] at h1 h2
      exact ⟨i,h1,h2⟩
  · rintro (h|⟨i,h1,h2⟩)
    · exact Or.inl h
    · right
      refine ⟨i,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.substF_eval,markedLengthD_internal A H Q]
      constructor
      · change teval A (Arithmetic.push i ρ) (liftT k)=A.succ i
        rwa [Arithmetic.liftT_eval]
      · change divRel A Q (teval A (Arithmetic.push i ρ) (liftT z)) i (oneA A)
        rwa [Arithmetic.liftT_eval]

theorem bitD_internal (H : A.Base) (Q : Half A) (ρ : A.Env) (z i : PATerm) :
    feval A ρ (bitD z i)↔BitRel A Q (teval A ρ z) (teval A ρ i) := by
  rw [bitD,Arithmetic.substF_eval,markedBitD_internal A H Q]
  rfl

-- Only independently specified length graph existence/functionality
-- remains; bit is literally the paid internal quotient/remainder relation.
structure WordGraphs (A : Arithmetic) (Q : Half A) where
  len : A.α→A.α
  len_exact : ∀ z k,LengthRel A Q z k↔k=len z

def wordModel (Q : Half A) (G : WordGraphs A Q) : Model where
  Num:=A.α
  Str:=A.α
  zero:=A.zero
  one:=A.succ A.zero
  add:=A.add
  mul:=A.mul
  length:=G.len
  le:=A.le
  bit:=fun i z=>BitRel A Q z i

theorem lenD_graph (H : A.Base) (Q : Half A) (G : WordGraphs A Q)
    (ρ : A.Env) (z k : PATerm) :
    feval A ρ (lenD z k) ↔ teval A ρ k=G.len (teval A ρ z) :=
  (lenD_internal A H Q ρ z k).trans (G.len_exact _ _)

theorem termD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (t : NTerm) (n s : TS) (z : PATerm) (ρ : A.Env) :
    feval A ρ (termD n s t z) ↔ teval A ρ z=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t := by
  induction t generalizing n s z ρ with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | length i => exact lenD_graph A H Q G _ _ _
  | add a b ia ib =>
    change (∃ x y, feval A (Arithmetic.push y (Arithmetic.push x ρ)) (dand (dand _ _) _)) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a at hx
      change y=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b at hy
      change teval A (Arithmetic.push y (Arithmetic.push x ρ)) (liftT (liftT z))=A.add x y at hz
      rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a,
        evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change teval A (Arithmetic.push _ (Arithmetic.push _ ρ)) (liftT (liftT z))=A.add _ _
      rwa [Arithmetic.liftT_eval,Arithmetic.liftT_eval]
  | mul a b ia ib =>
    change (∃ x y, feval A (Arithmetic.push y (Arithmetic.push x ρ)) (dand (dand _ _) _)) ↔ _
    constructor
    · rintro ⟨x,y,h⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2] at h
      obtain ⟨⟨hx,hy⟩,hz⟩:=h
      change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a at hx
      change y=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b at hy
      change teval A (Arithmetic.push y (Arithmetic.push x ρ)) (liftT (liftT z))=A.mul x y at hz
      rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval,hx,hy] at hz
      exact hz
    · intro hz
      refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a,
        evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,ia,ib,Arithmetic.env_lift2,Arithmetic.env_lift2]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change teval A (Arithmetic.push _ (Arithmetic.push _ ρ)) (liftT (liftT z))=A.mul _ _
      rwa [Arithmetic.liftT_eval,Arithmetic.liftT_eval]


theorem cmpD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (n s : TS) (a b : NTerm) (le : Bool) (ρ : A.Env) :
    feval A ρ (cmpD n s a b le) ↔
      if le then A.le (evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a) (evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b)
      else evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b := by
  change (∃ x y, feval A (Arithmetic.push y (Arithmetic.push x ρ)) (dand (dand _ _) _)) ↔ _
  constructor
  · rintro ⟨x,y,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,termD_model A H Q G,termD_model A H Q G,Arithmetic.env_lift2,Arithmetic.env_lift2] at h
    obtain ⟨⟨hx,hy⟩,hr⟩:=h
    change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a at hx
    change y=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b at hy
    subst x; subst y
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval A H,Arithmetic.teval,Arithmetic.push] at hr ⊢ <;> exact hr
  · intro h
    refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) a,evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) b,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,termD_model A H Q G,termD_model A H Q G,Arithmetic.env_lift2,Arithmetic.env_lift2]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval A H,Arithmetic.teval,Arithmetic.push] at h ⊢ <;> exact h


theorem numBoundD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (n s : TS) (t : NTerm) (ρ : A.Env) (x : A.α) :
    feval A (Arithmetic.push x ρ) (numBoundD n s t) ↔ A.le x (evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t) := by
  unfold numBoundD
  rw [cmpD_model A H Q G,Arithmetic.env_under,Arithmetic.env_liftMap,eval_renameTerm]
  rfl


theorem boundedD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (p : Formula) (n s : TS) (ρ : A.Env) :
    feval A ρ (boundedD n s p) ↔ Eval (wordModel A Q G) (envT A ρ n) (envT A ρ s) p := by
  induction p generalizing n s ρ with
  | falsum => change (A.zero=A.succ A.zero) ↔ False; exact ⟨fun h=>H.zeroNeOne h,False.elim⟩
  | truth => change (A.zero=A.zero) ↔ True; exact ⟨fun _=>trivial,fun _=>rfl⟩
  | eq a b => exact cmpD_model A H Q G _ _ _ _ false _
  | le a b => exact cmpD_model A H Q G _ _ _ _ true _
  | strEq i j => rfl
  | bit t j =>
    change (∃ x, feval A (Arithmetic.push x ρ) (dand _ _)) ↔ _
    constructor
    · rintro ⟨x,h⟩
      rw [Arithmetic.dand_eval,termD_model A H Q G,Arithmetic.env_liftMap,Arithmetic.env_liftMap,bitD_internal A H Q] at h
      obtain ⟨hx,hb⟩:=h
      change x=evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t at hx
      change BitRel A Q (teval A (Arithmetic.push x ρ) (liftT (s j))) x at hb
      rw [Arithmetic.liftT_eval,hx] at hb
      exact hb
    · intro h
      refine ⟨evalTerm (wordModel A Q G) (envT A ρ n) (envT A ρ s) t,?_⟩
      rw [Arithmetic.dand_eval,termD_model A H Q G,Arithmetic.env_liftMap,Arithmetic.env_liftMap,bitD_internal A H Q]
      refine ⟨rfl,?_⟩
      change BitRel A Q (teval A (Arithmetic.push _ ρ) (liftT (s j))) _
      rwa [Arithmetic.liftT_eval]
  | not p ih => simp [boundedD,Arithmetic.feval,Eval,ih]
  | and p q ih jh => simp [boundedD,Arithmetic.dand_eval,Eval,ih,jh]
  | or p q ih jh => simp [boundedD,Arithmetic.dor_eval,Eval,ih,jh]
  | implies p q ih jh => simp [boundedD,Arithmetic.feval,Eval,ih,jh]
  | allLE t p ih =>
    simp only [boundedD,Arithmetic.feval,numBoundD_model A H Q G,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | someLE t p ih =>
    change (∃ x, feval A (Arithmetic.push x ρ) (dand _ _)) ↔ _
    simp only [Arithmetic.dand_eval,numBoundD_model A H Q G,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl


open FullFormula
theorem fullD_model (H : A.Base) (Q : Half A) (G : WordGraphs A Q) (p : FullFormula) (n s : TS) (ρ : A.Env) :
    feval A ρ (fullD n s p) ↔ Holds (wordModel A Q G) (envT A ρ n) (envT A ρ s) p := by
  induction p generalizing n s ρ with
  | bounded p => exact boundedD_model A H Q G _ _ _ _
  | truth => change (A.zero=A.zero) ↔ True; exact ⟨fun _=>trivial,fun _=>rfl⟩
  | falsum => change (A.zero=A.succ A.zero) ↔ False; exact ⟨fun h=>H.zeroNeOne h,False.elim⟩
  | not p ih => simp [fullD,Arithmetic.feval,Holds,ih]
  | and p q ih jh => simp [fullD,Arithmetic.dand_eval,Holds,ih,jh]
  | or p q ih jh => simp [fullD,Arithmetic.dor_eval,Holds,ih,jh]
  | implies p q ih jh => simp [fullD,Arithmetic.feval,Holds,ih,jh]
  | allN p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | someN p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | allS p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl
  | someS p ih =>
    simp only [fullD,Arithmetic.feval,ih,Arithmetic.env_under,Arithmetic.env_liftMap]
    rfl


#print axioms termD_model
#print axioms boundedD_model
#print axioms fullD_model
end ATG.PAResearch.L2517
