import FullPA2517
namespace ATG.PAResearch.L2517
open PNP.Meta.PA
universe u

structure Arithmetic where
  α : Type u
  zero : α
  succ : α→α
  add : α→α→α
  mul : α→α→α
  le : α→α→Prop
  lt : α→α→Prop
  rem : α→α→α

namespace Arithmetic
abbrev Env (A : Arithmetic) := Nat→A.α

def push {A : Arithmetic} (x : A.α) (ρ : Env A) : Env A
  | 0=>x
  | i+1=>ρ i

def teval (A : Arithmetic) (ρ : Env A) : PATerm→A.α
  | .zero=>A.zero
  | .var i=>ρ i
  | .succ t=>A.succ (teval A ρ t)
  | .add s t=>A.add (teval A ρ s) (teval A ρ t)
  | .mul s t=>A.mul (teval A ρ s) (teval A ρ t)

def feval (A : Arithmetic) (ρ : Env A) : DFormula→Prop
  | .eq s t=>teval A ρ s=teval A ρ t
  | .imp p q=>feval A ρ p→feval A ρ q
  | .neg p=>¬feval A ρ p
  | .all p=>∀ x,feval A (push x ρ) p
  | .ex p=>∃ x,feval A (push x ρ) p

def beta (A : Arithmetic) (a b i : A.α) : A.α :=
  A.rem a (A.succ (A.mul (A.succ i) b))

structure Base (A : Arithmetic) : Prop where
  zeroNeOne : A.zero ≠ A.succ A.zero
  zeroLe : ∀ i,A.le A.zero i
  reflLe : ∀ i,A.le i i
  notLtZero : ∀ i,¬A.lt i A.zero
  ltSucc : ∀ i n, A.lt i (A.succ n) ↔ A.lt i n ∨ i=n
  ltLe : ∀ i n,A.lt i n→A.le i n
  succLe : ∀ i n,A.le (A.succ i) n↔A.lt i n
  leSucc : ∀ i n,A.le i (A.succ n) ↔ A.le i n ∨ i=A.succ n
  leDiff : ∀ i n,A.le i n ↔ ∃ x,A.add i x=n
  ltDiff : ∀ i n,A.lt i n ↔ ∃ x,A.add i (A.succ x)=n
  succPos : ∀ x,A.lt A.zero (A.succ x)
  remainder : ∀ a b r,A.lt A.zero b →
    (((∃ q,a=A.add (A.mul b q) r) ∧ A.lt r b)↔r=A.rem a b)

def Induction (A : Arithmetic) : Prop :=
  ∀ (f : DFormula) (ρ : Env A),
    feval A (push A.zero ρ) f →
    (∀ x,feval A (push x ρ) f→feval A (push (A.succ x) ρ) f) →
    ∀ x,feval A (push x ρ) f

structure BetaExtend (A : Arithmetic) : Prop where
  singleton : ∀ x,∃ a b,beta A a b A.zero=x
  append : ∀ a b n x,∃ c d,
    (∀ i,A.le i n→beta A c d i=beta A a b i) ∧ beta A c d (A.succ n)=x

variable (A : Arithmetic)

theorem liftT_eval (x : A.α) (ρ : Env A) (t : PATerm) :
    teval A (push x ρ) (liftT t)=teval A ρ t := by
  induction t <;> simp_all [teval,liftT,push]

theorem dand_eval (ρ : Env A) (p q : DFormula) :
    feval A ρ (dand p q) ↔ feval A ρ p ∧ feval A ρ q := by
  classical
  change (¬(feval A ρ p→¬feval A ρ q))↔_
  constructor
  · intro h
    by_cases hp : feval A ρ p
    · by_cases hq : feval A ρ q
      · exact ⟨hp,hq⟩
      · exact False.elim (h (fun _=>hq))
    · exact False.elim (h (fun hx=>False.elim (hp hx)))
  · rintro ⟨hp,hq⟩ h
    exact h hp hq

theorem dor_eval (ρ : Env A) (p q : DFormula) :
    feval A ρ (dor p q) ↔ feval A ρ p ∨ feval A ρ q := by
  classical
  change (¬feval A ρ p→feval A ρ q)↔_
  constructor
  · intro h
    by_cases hp : feval A ρ p
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · rintro (hp|hq) hn
    · exact False.elim (hn hp)
    · exact hq

theorem dle_eval (H : Base A) (ρ : Env A) (s t : PATerm) :
    feval A ρ (dle s t) ↔ A.le (teval A ρ s) (teval A ρ t) := by
  change (∃ x,A.add (teval A (push x ρ) (liftT s)) x=
    teval A (push x ρ) (liftT t))↔_
  simp only [liftT_eval]
  exact (H.leDiff _ _).symm

theorem dlt_eval (H : Base A) (ρ : Env A) (s t : PATerm) :
    feval A ρ (dlt s t) ↔ A.lt (teval A ρ s) (teval A ρ t) := by
  change (∃ x,A.add (teval A (push x ρ) (liftT s)) (A.succ x)=
    teval A (push x ρ) (liftT t))↔_
  simp only [liftT_eval]
  exact (H.ltDiff _ _).symm

theorem dexBelow_eval (H : Base A) (ρ : Env A) (t : PATerm) (f : DFormula) :
    feval A ρ (dexBelow t f) ↔ ∃ x,A.lt x (teval A ρ t)∧feval A (push x ρ) f := by
  change (∃ x, feval A (push x ρ) (dand (dlt (.var 0) (liftT t)) f))↔_
  simp only [dand_eval,dlt_eval A H,liftT_eval,teval,push]

theorem dallBelow_eval (H : Base A) (ρ : Env A) (t : PATerm) (f : DFormula) :
    feval A ρ (dallBelow t f) ↔ ∀ x,A.lt x (teval A ρ t)→feval A (push x ρ) f := by
  classical
  change (¬feval A ρ (dexBelow t (.neg f)))↔_
  rw [dexBelow_eval A H]
  constructor
  · intro h x hx
    by_cases hp : feval A (push x ρ) f
    · exact hp
    · exact False.elim (h ⟨x,hx,hp⟩)
  · rintro h ⟨x,hx,hf⟩
    exact hf (h x hx)

theorem drem_eval (H : Base A) (ρ : Env A) (s t r : PATerm)
    (ht:A.lt A.zero (teval A ρ t)) :
    feval A ρ (drem s t r) ↔ teval A ρ r=A.rem (teval A ρ s) (teval A ρ t) := by
  unfold drem
  rw [dand_eval,dlt_eval A H]
  change ((∃ x,teval A (push x ρ) (liftT s)=A.add
      (A.mul (teval A (push x ρ) (liftT t)) x) (teval A (push x ρ) (liftT r)))∧_)↔_
  simp only [liftT_eval]
  exact H.remainder _ _ _ ht

theorem dbeta_eval (H : Base A) (ρ : Env A) (a b i x : PATerm) :
    feval A ρ (dbeta a b i x) ↔ teval A ρ x=beta A (teval A ρ a) (teval A ρ b) (teval A ρ i) := by
  unfold dbeta
  exact drem_eval A H _ _ _ _ (H.succPos _)

def envT (ρ : Env A) (s : TS) : Env A := fun i=>teval A ρ (s i)

theorem substT_eval (ρ : Env A) (s : TS) (t : PATerm) :
    teval A ρ (substT s t)=teval A (envT A ρ s) t := by
  induction t <;> simp_all [substT,teval,envT]

theorem env_under (ρ : Env A) (s : TS) (x : A.α) :
    envT A (push x ρ) (under s)=push x (envT A ρ s) := by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact liftT_eval _ _ _ _

theorem env_liftMap (ρ : Env A) (s : TS) (x : A.α) :
    envT A (push x ρ) (liftMap s)=envT A ρ s := by
  funext i
  exact liftT_eval A x ρ (s i)

theorem env_lift2 (ρ : Env A) (s : TS) (x y : A.α) :
    envT A (push y (push x ρ)) (lift2 s)=envT A ρ s := by
  rw [lift2,env_liftMap,env_liftMap]

theorem substF_eval (f : DFormula) (ρ : Env A) (s : TS) :
    feval A ρ (substF s f)↔feval A (envT A ρ s) f := by
  induction f generalizing ρ s with
  | eq a b=>simp [substF,feval,substT_eval]
  | neg p ih=>simp [substF,feval,ih]
  | imp p q ih jh=>simp [substF,feval,ih,jh]
  | all p ih=>simp [substF,feval,ih,env_under]
  | ex p ih=>simp [substF,feval,ih,env_under]

#print axioms dbeta_eval
#print axioms substF_eval
end Arithmetic
end ATG.PAResearch.L2517
