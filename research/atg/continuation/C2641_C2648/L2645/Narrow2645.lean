import PNP.Meta.PACourse

-- EXACT DECLARATIONS FROM C2513_C2520/L2517/SubPA2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA

abbrev TS := Nat→PATerm
def substT (s : TS) : PATerm→PATerm
  | .var i => s i
  | .zero => .zero
  | .succ t => .succ (substT s t)
  | .add a b => .add (substT s a) (substT s b)
  | .mul a b => .mul (substT s a) (substT s b)

def under (s : TS) : TS
  | 0 => .var 0
  | i+1 => liftT (s i)

def substF (s : TS) : DFormula→DFormula
  | .eq a b => .eq (substT s a) (substT s b)
  | .neg f => .neg (substF s f)
  | .imp f g => .imp (substF s f) (substF s g)
  | .all f => .all (substF (under s) f)
  | .ex f => .ex (substF (under s) f)

def env (ρ : Nat→Nat) (s : TS) : Nat→Nat := fun i=>(s i).evalE ρ

theorem substT_eval (ρ : Nat→Nat) (s : TS) (t : PATerm) :
    (substT s t).evalE ρ=t.evalE (env ρ s) := by
  induction t <;> simp_all [substT,PATerm.evalE,env]

theorem env_under (ρ : Nat→Nat) (s : TS) (x : Nat) :
    env (pushE x ρ) (under s)=pushE x (env ρ s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact liftT_evalE x ρ (s i)

theorem substF_eval (f : DFormula) (ρ : Nat→Nat) (s : TS) :
    (substF s f).evalE ρ ↔ f.evalE (env ρ s) := by
  induction f generalizing ρ s with
  | eq a b => simp [substF,DFormula.evalE,substT_eval]
  | neg f ih => simp [substF,DFormula.evalE,ih]
  | imp f g ih jh => simp [substF,DFormula.evalE,ih,jh]
  | all f ih => simp [substF,DFormula.evalE,ih,env_under]
  | ex f ih => simp [substF,DFormula.evalE,ih,env_under]

def args2 (a b : PATerm) : TS
  | 0=>a
  | 1=>b
  | _=>.zero


end ATG.PAResearch.L2517

-- EXACT DECLARATIONS FROM C2513_C2520/L2517/FullPA2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA

def liftMap (s : TS) : TS := fun i=>liftT (s i)
def lift2 (s : TS) : TS := liftMap (liftMap s)


end ATG.PAResearch.L2517

-- EXACT DECLARATIONS FROM C2513_C2520/L2517/ModelPA2517.lean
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

-- EXACT DECLARATIONS FROM C2513_C2520/L2517/MarkedModel2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA
variable (A : Arithmetic)
def oneA : A.α := A.succ A.zero
def twoA : A.α := A.succ (oneA A)


end ATG.PAResearch.L2517

-- EXACT DECLARATIONS FROM C2513_C2520/L2517/MarkedModel2517.lean
namespace ATG.PAResearch.L2517
open PNP.Meta.PA Arithmetic
variable (A : Arithmetic)
def equalPrefixD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
      (dbeta (.var 5) (.var 6) (.var 1) (.var 0))))

theorem equalPrefixD_internal (H : A.Base) (ρ : A.Env) :
    feval A ρ equalPrefixD↔
      (A.le (ρ 0) (ρ 1)→beta A (ρ 2) (ρ 3) (ρ 0)=beta A (ρ 4) (ρ 5) (ρ 0)) := by
  unfold equalPrefixD
  change (feval A ρ (dle _ _)→∃ x,feval A (push x ρ) (dand _ _))↔_
  rw [dle_eval A H]
  constructor
  · intro h hi
    obtain ⟨x,hx⟩:=h hi
    rw [dand_eval,dbeta_eval A H,dbeta_eval A H] at hx
    exact hx.1.symm.trans hx.2
  · intro h hi
    refine ⟨beta A (ρ 2) (ρ 3) (ρ 0),?_⟩
    rw [dand_eval,dbeta_eval A H,dbeta_eval A H]
    exact ⟨rfl,h hi⟩

def compareEnv (n a b c d : A.α) : A.Env
  | 0=>n
  | 1=>a
  | 2=>b
  | 3=>c
  | 4=>d
  | _=>A.zero

theorem histories_unique (H : A.Base) (I : A.Induction)
    (n a b c d : A.α) (f : A.α→A.α→A.α)
    (h0:beta A a b A.zero=beta A c d A.zero)
    (ha:∀ i,A.lt i n→beta A a b (A.succ i)=f i (beta A a b i))
    (hc:∀ i,A.lt i n→beta A c d (A.succ i)=f i (beta A c d i)) :
    ∀ i,A.le i n→beta A a b i=beta A c d i := by
  let ρ:=compareEnv A n a b c d
  have hs:∀ i,feval A (push i ρ) equalPrefixD ↔
      (A.le i n→beta A a b i=beta A c d i) :=
    fun i=>equalPrefixD_internal A H _
  have hb:feval A (push A.zero ρ) equalPrefixD := (hs _).mpr (fun _=>h0)
  have step (i : A.α) (hi:feval A (push i ρ) equalPrefixD) :
      feval A (push (A.succ i) ρ) equalPrefixD := by
    apply (hs _).mpr
    intro hi'
    have hlt: A.lt i n := (H.succLe _ _).mp hi'
    have he:= (hs _).mp hi (H.ltLe _ _ hlt)
    rw [ha _ hlt,hc _ hlt,he]
  intro i hi
  exact (hs _).mp (I equalPrefixD ρ hb step i) hi


end ATG.PAResearch.L2517

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PAAlgebra2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

def peano0 : DFormula := .all (.neg (.eq (.succ (.var 0)) .zero))
def peanoInj : DFormula := .all (.all
  (.imp (.eq (.succ (.var 1)) (.succ (.var 0))) (.eq (.var 1) (.var 0))))
def peanoAdd0 : DFormula := .all (.eq (.add (.var 0) .zero) (.var 0))
def peanoAddS : DFormula := .all (.all
  (.eq (.add (.var 1) (.succ (.var 0))) (.succ (.add (.var 1) (.var 0)))))
def peanoMul0 : DFormula := .all (.eq (.mul (.var 0) .zero) .zero)
def peanoMulS : DFormula := .all (.all
  (.eq (.mul (.var 1) (.succ (.var 0))) (.add (.mul (.var 1) (.var 0)) (.var 1))))

def PeanoAxioms : List DFormula :=
  [peano0,peanoInj,peanoAdd0,peanoAddS,peanoMul0,peanoMulS]

def ModelsPA (A : Arithmetic) : Prop :=
  (∀ p∈PeanoAxioms,∀ ρ:A.Env,feval A ρ p) ∧ A.Induction

structure Core (A : Arithmetic) : Prop where
  noZero : ∀ x,A.succ x≠A.zero
  inj : ∀ x y,A.succ x=A.succ y→x=y
  add0 : ∀ x,A.add x A.zero=x
  addS : ∀ x y,A.add x (A.succ y)=A.succ (A.add x y)
  mul0 : ∀ x,A.mul x A.zero=A.zero
  mulS : ∀ x y,A.mul x (A.succ y)=A.add (A.mul x y) x
  induction : A.Induction

theorem core_of_literal_PA (P : ModelsPA A) : Core A := by
  let ρ:A.Env := fun _=>A.zero
  refine ⟨?_,?_,?_,?_,?_,?_,P.2⟩
  · exact P.1 peano0 (by simp [PeanoAxioms]) ρ
  · exact P.1 peanoInj (by simp [PeanoAxioms]) ρ
  · exact P.1 peanoAdd0 (by simp [PeanoAxioms]) ρ
  · exact P.1 peanoAddS (by simp [PeanoAxioms]) ρ
  · exact P.1 peanoMul0 (by simp [PeanoAxioms]) ρ
  · exact P.1 peanoMulS (by simp [PeanoAxioms]) ρ

def env1 (a : A.α) : A.Env := fun _=>a
def env2 (a b : A.α) : A.Env
  | 0=>a
  | _=>b

theorem zero_add (C : Core A) (x : A.α) : A.add A.zero x=x := by
  let f:DFormula:=.eq (.add .zero (.var 0)) (.var 0)
  let ρ:=env1 A A.zero
  exact C.induction f ρ (C.add0 _) (fun y hy=>by
    change A.add A.zero y=y at hy
    change A.add A.zero (A.succ y)=A.succ y
    rw [C.addS,hy]) x

theorem succ_add (C : Core A) (x y : A.α) :
    A.add (A.succ x) y=A.succ (A.add x y) := by
  let f:DFormula:=.eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0)))
  let ρ:=env1 A x
  exact C.induction f ρ (by
    change A.add (A.succ x) A.zero=A.succ (A.add x A.zero)
    rw [C.add0,C.add0]) (fun z hz=>by
    change A.add (A.succ x) z=A.succ (A.add x z) at hz
    change A.add (A.succ x) (A.succ z)=A.succ (A.add x (A.succ z))
    rw [C.addS,C.addS,hz]) y

theorem add_assoc (C : Core A) (x y z : A.α) :
    A.add (A.add x y) z=A.add x (A.add y z) := by
  let f:DFormula:=.eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0)))
  let ρ:=env2 A x y
  exact C.induction f ρ (by
    change A.add (A.add x y) A.zero=A.add x (A.add y A.zero)
    rw [C.add0,C.add0]) (fun w hw=>by
    change A.add (A.add x y) w=A.add x (A.add y w) at hw
    change A.add (A.add x y) (A.succ w)=A.add x (A.add y (A.succ w))
    rw [C.addS,C.addS,C.addS,hw]) z

theorem add_comm (C : Core A) (x y : A.α) :
    A.add x y=A.add y x := by
  let f:DFormula:=.eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1))
  let ρ:=env1 A x
  exact C.induction f ρ (by
    change A.add x A.zero=A.add A.zero x
    rw [C.add0,zero_add A C]) (fun z hz=>by
    change A.add x z=A.add z x at hz
    change A.add x (A.succ z)=A.add (A.succ z) x
    rw [C.addS,succ_add A C,hz]) y

theorem add_cancel_right (C : Core A) (x y z:A.α) :
    A.add x z=A.add y z→x=y := by
  let f:DFormula:=.imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0))) (.eq (.var 1) (.var 2))
  let ρ:=env2 A x y
  exact C.induction f ρ (by
    change A.add x A.zero=A.add y A.zero→x=y
    rw [C.add0,C.add0]; exact id) (fun w hw=>by
    change A.add x w=A.add y w→x=y at hw
    change A.add x (A.succ w)=A.add y (A.succ w)→x=y
    rw [C.addS,C.addS]
    exact fun h=>hw (C.inj _ _ h)) z

theorem add_cancel_left (C : Core A) (x y z:A.α) :
    A.add z x=A.add z y→x=y := by
  rw [add_comm A C z x,add_comm A C z y]
  exact add_cancel_right A C x y z

theorem zero_mul (C : Core A) (x:A.α) : A.mul A.zero x=A.zero := by
  let f:DFormula:=.eq (.mul .zero (.var 0)) .zero
  let ρ:=env1 A A.zero
  exact C.induction f ρ (C.mul0 _) (fun y hy=>by
    change A.mul A.zero y=A.zero at hy
    change A.mul A.zero (A.succ y)=A.zero
    rw [C.mulS,hy,C.add0]) x

theorem mul_one (C : Core A) (x:A.α) : A.mul x (A.succ A.zero)=x := by
  rw [C.mulS,C.mul0,zero_add A C]

theorem succ_mul (C : Core A) (x y:A.α) :
    A.mul (A.succ x) y=A.add (A.mul x y) y := by
  let f:DFormula:=.eq (.mul (.succ (.var 1)) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0))
  let ρ:=env1 A x
  exact C.induction f ρ (by
    change A.mul (A.succ x) A.zero=A.add (A.mul x A.zero) A.zero
    rw [C.mul0,C.mul0,C.add0]) (fun z hz=>by
    change A.mul (A.succ x) z=A.add (A.mul x z) z at hz
    change A.mul (A.succ x) (A.succ z)=A.add (A.mul x (A.succ z)) (A.succ z)
    rw [C.mulS,hz,C.mulS, C.addS,C.addS]
    rw [add_assoc A C,add_assoc A C,add_comm A C z x]) y

theorem mul_comm (C : Core A) (x y:A.α) :
    A.mul x y=A.mul y x := by
  let f:DFormula:=.eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1))
  let ρ:=env1 A x
  exact C.induction f ρ (by
    change A.mul x A.zero=A.mul A.zero x
    rw [C.mul0,zero_mul A C]) (fun z hz=>by
    change A.mul x z=A.mul z x at hz
    change A.mul x (A.succ z)=A.mul (A.succ z) x
    rw [C.mulS,succ_mul A C,hz]) y

theorem mul_add (C : Core A) (x y z:A.α) :
    A.mul x (A.add y z)=A.add (A.mul x y) (A.mul x z) := by
  let f:DFormula:=.eq (.mul (.var 1) (.add (.var 2) (.var 0)))
    (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0)))
  let ρ:=env2 A x y
  exact C.induction f ρ (by
    change A.mul x (A.add y A.zero)=A.add (A.mul x y) (A.mul x A.zero)
    rw [C.add0,C.mul0,C.add0]) (fun w hw=>by
    change A.mul x (A.add y w)=A.add (A.mul x y) (A.mul x w) at hw
    change A.mul x (A.add y (A.succ w))=A.add (A.mul x y) (A.mul x (A.succ w))
    rw [C.addS,C.mulS,C.mulS,hw,add_assoc A C]) z

theorem add_mul (C : Core A) (x y z:A.α) :
    A.mul (A.add x y) z=A.add (A.mul x z) (A.mul y z) := by
  rw [mul_comm A C (A.add x y) z,mul_add A C,mul_comm A C z x,mul_comm A C z y]

theorem mul_assoc (C : Core A) (x y z:A.α) :
    A.mul (A.mul x y) z=A.mul x (A.mul y z) := by
  let f:DFormula:=.eq (.mul (.mul (.var 1) (.var 2)) (.var 0))
    (.mul (.var 1) (.mul (.var 2) (.var 0)))
  let ρ:=env2 A x y
  exact C.induction f ρ (by
    change A.mul (A.mul x y) A.zero=A.mul x (A.mul y A.zero)
    rw [C.mul0,C.mul0,C.mul0]) (fun w hw=>by
    change A.mul (A.mul x y) w=A.mul x (A.mul y w) at hw
    change A.mul (A.mul x y) (A.succ w)=A.mul x (A.mul y (A.succ w))
    rw [C.mulS,C.mulS,mul_add A C,hw]) z

#print axioms core_of_literal_PA
#print axioms add_assoc
#print axioms add_comm
#print axioms add_cancel_right
#print axioms succ_mul
#print axioms mul_comm
#print axioms mul_add
#print axioms mul_assoc
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PAOrder2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

def leP (x y:A.α) : Prop := ∃ d,A.add x d=y
def ltP (x y:A.α) : Prop := ∃ d,A.add x (A.succ d)=y

theorem dle_eval_pure (ρ : A.Env) (s t:PATerm) :
    feval A ρ (dle s t)↔leP A (teval A ρ s) (teval A ρ t) := by
  change (∃ d,A.add (teval A (push d ρ) (liftT s)) d=teval A (push d ρ) (liftT t))↔_
  simp only [Arithmetic.liftT_eval]
  rfl

theorem dlt_eval_pure (ρ : A.Env) (s t:PATerm) :
    feval A ρ (dlt s t)↔ltP A (teval A ρ s) (teval A ρ t) := by
  change (∃ d,A.add (teval A (push d ρ) (liftT s)) (A.succ d)=teval A (push d ρ) (liftT t))↔_
  simp only [Arithmetic.liftT_eval]
  rfl

def predD : DFormula :=
  dor (.eq (.var 0) .zero) (.ex (.eq (.var 1) (.succ (.var 0))))

theorem predD_exact (ρ:A.Env) :
    feval A ρ predD↔(ρ 0=A.zero∨∃ x,ρ 0=A.succ x) := by
  unfold predD
  rw [Arithmetic.dor_eval]
  rfl

theorem zero_or_succ (C:Core A) (x:A.α) : x=A.zero∨∃ y,x=A.succ y := by
  let ρ:=env1 A A.zero
  apply (predD_exact A (push x ρ)).mp
  exact C.induction predD ρ ((predD_exact A _).mpr (Or.inl rfl))
    (fun y _=>(predD_exact A _).mpr (Or.inr ⟨y,rfl⟩)) x

theorem le_refl (C:Core A) (x:A.α) : leP A x x := ⟨A.zero,C.add0 x⟩
theorem zero_le (C:Core A) (x:A.α) : leP A A.zero x := ⟨x,zero_add A C x⟩
theorem succ_pos (C:Core A) (x:A.α) : ltP A A.zero (A.succ x) := ⟨x,zero_add A C _⟩
theorem lt_self_succ (C:Core A) (x:A.α) : ltP A x (A.succ x) :=
  ⟨A.zero,by rw [C.addS,C.add0]⟩
theorem not_lt_zero (C:Core A) (x:A.α) : ¬ltP A x A.zero := by
  rintro ⟨d,hd⟩
  rw [C.addS] at hd
  exact C.noZero _ hd

theorem lt_irrefl (C:Core A) (x:A.α) : ¬ltP A x x := by
  rintro ⟨d,hd⟩
  have he:A.add x (A.succ d)=A.add x A.zero := hd.trans (C.add0 x).symm
  exact C.noZero _ (add_cancel_left A C _ _ _ he)

theorem lt_le (x y:A.α) : ltP A x y→leP A x y := by
  rintro ⟨d,hd⟩
  exact ⟨A.succ d,hd⟩

theorem le_trans (C:Core A) (x y z:A.α) (hxy:leP A x y) (hyz:leP A y z) :
    leP A x z := by
  obtain ⟨a,ha⟩:=hxy
  obtain ⟨b,hb⟩:=hyz
  exact ⟨A.add a b,by rw [←add_assoc A C,ha,hb]⟩

theorem lt_le_trans (C:Core A) (x y z:A.α) (hxy:ltP A x y) (hyz:leP A y z) :
    ltP A x z := by
  obtain ⟨a,ha⟩:=hxy
  obtain ⟨b,hb⟩:=hyz
  refine ⟨A.add a b,?_⟩
  rw [←succ_add A C a b,←add_assoc A C,ha,hb]

theorem le_lt_trans (C:Core A) (x y z:A.α) (hxy:leP A x y) (hyz:ltP A y z) :
    ltP A x z := by
  obtain ⟨a,ha⟩:=hxy
  obtain ⟨b,hb⟩:=hyz
  refine ⟨A.add a b,?_⟩
  rw [←C.addS a b,←add_assoc A C,ha,hb]

theorem lt_trans (C:Core A) (x y z:A.α) (hxy:ltP A x y) (hyz:ltP A y z) :
    ltP A x z := lt_le_trans A C x y z hxy (lt_le A _ _ hyz)

theorem lt_succ_le (C:Core A) (x y:A.α) : ltP A x (A.succ y)↔leP A x y := by
  constructor
  · rintro ⟨d,hd⟩
    rw [C.addS] at hd
    exact ⟨d,C.inj _ _ hd⟩
  · rintro ⟨d,hd⟩
    exact ⟨d,by rw [C.addS,hd]⟩

theorem succ_le_lt (C:Core A) (x y:A.α) : leP A (A.succ x) y↔ltP A x y := by
  constructor <;> rintro ⟨d,hd⟩
  · refine ⟨d,?_⟩
    rw [C.addS]
    rw [succ_add A C] at hd
    exact hd
  · refine ⟨d,?_⟩
    rw [succ_add A C]
    rw [C.addS] at hd
    exact hd

theorem le_lt_or_eq (C:Core A) (x y:A.α) : leP A x y↔ltP A x y∨x=y := by
  constructor
  · rintro ⟨d,hd⟩
    rcases zero_or_succ A C d with h|⟨e,h⟩
    · right; rw [h,C.add0] at hd; exact hd
    · left; exact ⟨e,by rwa [←h]⟩
  · rintro (h|rfl)
    · exact lt_le A _ _ h
    · exact le_refl A C _

theorem lt_succ_cases (C:Core A) (x y:A.α) :
    ltP A x (A.succ y)↔ltP A x y∨x=y :=
  (lt_succ_le A C _ _).trans (le_lt_or_eq A C _ _)

theorem le_succ_cases (C:Core A) (x y:A.α) :
    leP A x (A.succ y)↔leP A x y∨x=A.succ y := by
  rw [le_lt_or_eq A C x (A.succ y),lt_succ_le A C]

theorem zero_or_pos (C:Core A) (x:A.α) : x=A.zero∨ltP A A.zero x := by
  rcases zero_or_succ A C x with h|⟨d,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,by rw [zero_add A C,←h]⟩

theorem pos_ne_zero (C:Core A) (x:A.α) (h:ltP A A.zero x) : x≠A.zero := by
  intro he; subst x; exact not_lt_zero A C _ h

-- Actual trichotomy through a literal PA formula, not an assumed linear order.
def trichD : DFormula :=
  dor (dlt (.var 1) (.var 0)) (dor (.eq (.var 1) (.var 0)) (dlt (.var 0) (.var 1)))

theorem trichD_exact (ρ:A.Env) :
    feval A ρ trichD↔ltP A (ρ 1) (ρ 0)∨ρ 1=ρ 0∨ltP A (ρ 0) (ρ 1) := by
  unfold trichD
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,dlt_eval_pure,dlt_eval_pure]
  rfl

theorem trichotomy (C:Core A) (x y:A.α) :
    ltP A x y∨x=y∨ltP A y x := by
  let ρ:=env1 A x
  have hs:∀ t,feval A (push t ρ) trichD ↔ ltP A x t∨x=t∨ltP A t x :=
    fun t=>trichD_exact A _
  have hb:feval A (push A.zero ρ) trichD := by
    apply (hs _).mpr
    rcases zero_or_pos A C x with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have step (t:A.α) (ht:feval A (push t ρ) trichD) :
      feval A (push (A.succ t) ρ) trichD := by
    apply (hs _).mpr
    rcases (hs _).mp ht with h|h|h
    · exact Or.inl ((lt_succ_cases A C _ _).mpr (Or.inl h))
    · exact Or.inl ((lt_succ_cases A C _ _).mpr (Or.inr h))
    · rcases (succ_le_lt A C t x).mpr h |> (le_lt_or_eq A C (A.succ t) x).mp with he|he
      · exact Or.inr (Or.inr he)
      · exact Or.inr (Or.inl he.symm)
  exact (hs _).mp (C.induction trichD ρ hb step y)

theorem le_total (C:Core A) (x y:A.α) : leP A x y∨leP A y x := by
  rcases trichotomy A C x y with h|rfl|h
  · exact Or.inl (lt_le A _ _ h)
  · exact Or.inl (le_refl A C _)
  · exact Or.inr (lt_le A _ _ h)

theorem le_antisymm (C:Core A) (x y:A.α) (hxy:leP A x y) (hyx:leP A y x) : x=y := by
  rcases trichotomy A C x y with h|h|h
  · exact False.elim (lt_irrefl A C x (lt_le_trans A C _ _ _ h hyx))
  · exact h
  · exact False.elim (lt_irrefl A C y (lt_le_trans A C _ _ _ h hxy))

theorem lt_not_le (C:Core A) (x y:A.α) (hlt:ltP A x y) : ¬leP A y x :=
  fun h=>lt_irrefl A C _ (lt_le_trans A C _ _ _ hlt h)

theorem not_lt_le (C:Core A) (x y:A.α) : ¬ltP A x y→leP A y x := by
  intro h
  rcases trichotomy A C x y with h'|he|h'
  · exact False.elim (h h')
  · subst y; exact le_refl A C _
  · exact lt_le A _ _ h'

theorem add_ge_left (x y:A.α) : leP A x (A.add x y) := ⟨y,rfl⟩
theorem add_ge_right (C:Core A) (x y:A.α) : leP A y (A.add x y) :=
  ⟨x,add_comm A C _ _⟩

theorem add_mono_left (C:Core A) (a b c:A.α) (h:leP A a b) :
    leP A (A.add c a) (A.add c b) := by
  obtain ⟨d,hd⟩:=h
  exact ⟨d,by rw [add_assoc A C,hd]⟩

theorem add_lt_mono_left (C:Core A) (a b c:A.α) (h:ltP A a b) :
    ltP A (A.add c a) (A.add c b) := by
  obtain ⟨d,hd⟩:=h
  exact ⟨d,by rw [add_assoc A C,hd]⟩

theorem add_le_cancel_left (C:Core A) (a b c:A.α)
    (h:leP A (A.add c a) (A.add c b)) : leP A a b := by
  obtain ⟨d,hd⟩:=h
  rw [add_assoc A C] at hd
  exact ⟨d,add_cancel_left A C _ _ _ hd⟩

theorem add_lt_cancel_left (C:Core A) (a b c:A.α)
    (h:ltP A (A.add c a) (A.add c b)) : ltP A a b := by
  obtain ⟨d,hd⟩:=h
  rw [add_assoc A C] at hd
  exact ⟨d,add_cancel_left A C _ _ _ hd⟩

theorem positive_mul (C:Core A) (x y:A.α)
    (hx:ltP A A.zero x) (hy:ltP A A.zero y) : ltP A A.zero (A.mul x y) := by
  obtain ⟨d,hd⟩:=hy
  rw [zero_add A C] at hd
  rw [←hd,C.mulS]
  exact lt_le_trans A C _ _ _ hx (add_ge_right A C _ _)

theorem mul_mono_left (C:Core A) (a b c:A.α) (h:leP A a b) :
    leP A (A.mul c a) (A.mul c b) := by
  obtain ⟨d,hd⟩:=h
  exact ⟨A.mul c d,by rw [←mul_add A C,hd]⟩

theorem mul_lt_mono_left (C:Core A) (a b c:A.α) (hc:ltP A A.zero c) (h:ltP A a b) :
    ltP A (A.mul c a) (A.mul c b) := by
  obtain ⟨d,hd⟩:=h
  obtain ⟨e,he⟩:=positive_mul A C c (A.succ d) hc (succ_pos A C _)
  rw [zero_add A C] at he
  exact ⟨e,by rw [he,←mul_add A C,hd]⟩

#print axioms zero_or_succ
#print axioms lt_succ_le
#print axioms succ_le_lt
#print axioms trichotomy
#print axioms le_antisymm
#print axioms positive_mul
#print axioms mul_lt_mono_left
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PADivision2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

def DivRel (x n q r:A.α) : Prop :=
  x=A.add (A.mul n q) r ∧ ltP A r n

-- Literal formula, free x=0,n=1. Exist quotient q then remainder r.
def divisionD : DFormula :=
  .ex (.ex (dand
    (.eq (.var 2) (.add (.mul (.var 3) (.var 1)) (.var 0)))
    (dlt (.var 0) (.var 3))))

theorem divisionD_exact (ρ:A.Env) :
    feval A ρ divisionD↔∃ q r,DivRel A (ρ 0) (ρ 1) q r := by
  unfold divisionD
  change (∃ q r,feval A (push r (push q ρ)) (dand _ _))↔_
  constructor
  · rintro ⟨q,r,h⟩
    rw [Arithmetic.dand_eval,dlt_eval_pure] at h
    exact ⟨q,r,h⟩
  · rintro ⟨q,r,h⟩
    refine ⟨q,r,?_⟩
    rw [Arithmetic.dand_eval,dlt_eval_pure]
    exact h

theorem div_exists (C:Core A) (x n:A.α) (hn:ltP A A.zero n) :
    ∃ q r,DivRel A x n q r := by
  let ρ:=env1 A n
  have hs:∀ i,feval A (push i ρ) divisionD↔∃ q r,DivRel A i n q r :=
    fun i=>divisionD_exact A _
  have hb:feval A (push A.zero ρ) divisionD := by
    apply (hs _).mpr
    refine ⟨A.zero,A.zero,?_,hn⟩
    rw [C.mul0,C.add0]
  have step (i:A.α) (hi:feval A (push i ρ) divisionD) :
      feval A (push (A.succ i) ρ) divisionD := by
    obtain ⟨q,r,he,hr⟩:=(hs _).mp hi
    apply (hs _).mpr
    have hle:leP A (A.succ r) n:=(succ_le_lt A C _ _).mpr hr
    rcases (le_lt_or_eq A C _ _).mp hle with hlt|heq
    · refine ⟨q,A.succ r,?_,hlt⟩
      rw [C.addS,←he]
    · refine ⟨A.succ q,A.zero,?_,hn⟩
      rw [C.add0,C.mulS,←heq,C.addS,he,heq]
  exact (hs _).mp (C.induction divisionD ρ hb step x)

theorem div_bound (C:Core A) (x n q r:A.α) (h:DivRel A x n q r) :
    leP A (A.mul n q) x ∧ ltP A x (A.mul n (A.succ q)) := by
  obtain ⟨he,hr⟩:=h
  constructor
  · exact ⟨r,he.symm⟩
  · rw [C.mulS,he]
    exact add_lt_mono_left A C _ _ _ hr

theorem div_quot_unique (C:Core A) (x n q r q' r':A.α)
    (h:DivRel A x n q r) (h':DivRel A x n q' r') : q=q' := by
  have hbound:=div_bound A C x n q r h
  have hbound':=div_bound A C x n q' r' h'
  rcases trichotomy A C q q' with hlt|he|hlt
  · have hm:leP A (A.mul n (A.succ q)) (A.mul n q') :=
      mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
    exact False.elim (lt_not_le A C _ _ hbound.2 (le_trans A C _ _ _ hm hbound'.1))
  · exact he
  · have hm:leP A (A.mul n (A.succ q')) (A.mul n q) :=
      mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
    exact False.elim (lt_not_le A C _ _ hbound'.2 (le_trans A C _ _ _ hm hbound.1))

theorem div_unique (C:Core A) (x n q r q' r':A.α)
    (h:DivRel A x n q r) (h':DivRel A x n q' r') : q=q'∧r=r' := by
  have hq:=div_quot_unique A C x n q r q' r' h h'
  subst q'
  exact ⟨rfl,add_cancel_left A C _ _ _ (h.1.symm.trans h'.1)⟩

noncomputable def qval (C:Core A) (x n:A.α) (hn:ltP A A.zero n) : A.α :=
  Classical.choose (div_exists A C x n hn)
noncomputable def rval (C:Core A) (x n:A.α) (hn:ltP A A.zero n) : A.α :=
  Classical.choose (Classical.choose_spec (div_exists A C x n hn))

theorem div_selected (C:Core A) (x n:A.α) (hn:ltP A A.zero n) :
    DivRel A x n (qval A C x n hn) (rval A C x n hn) :=
  Classical.choose_spec (Classical.choose_spec (div_exists A C x n hn))

noncomputable def intendedRem (C:Core A) (x n:A.α) : A.α := by
  classical
  exact if hn:ltP A A.zero n then rval A C x n hn else x

noncomputable def intendedDiv (C:Core A) (x n:A.α) : A.α := by
  classical
  exact if hn:ltP A A.zero n then qval A C x n hn else A.zero

theorem intended_div_graph (C:Core A) (x n:A.α) (hn:ltP A A.zero n) :
    DivRel A x n (intendedDiv A C x n) (intendedRem A C x n) := by
  classical
  simpa [intendedDiv,intendedRem,hn] using div_selected A C x n hn

theorem remainder_unique (C:Core A) (x n r:A.α) (hn:ltP A A.zero n) :
    (((∃ q,x=A.add (A.mul n q) r)∧ltP A r n)↔r=intendedRem A C x n) := by
  constructor
  · rintro ⟨⟨q,hq⟩,hr⟩
    exact (div_unique A C x n q r _ _ ⟨hq,hr⟩ (intended_div_graph A C x n hn)).2
  · rintro rfl
    have h:=intended_div_graph A C x n hn
    exact ⟨⟨_,h.1⟩,h.2⟩

-- Actual comparison graph for the selected quotient, no external division
-- primitive is assumed in the pure Peano model.
theorem quotient_range (C:Core A) (x n q:A.α) (hn:ltP A A.zero n) :
    (leP A (A.mul n q) x∧ltP A x (A.add (A.mul n q) n))↔
      q=intendedDiv A C x n := by
  let q0:=intendedDiv A C x n
  have hb:=div_bound A C x n q0 _ (intended_div_graph A C x n hn)
  constructor
  · intro h
    rcases trichotomy A C q q0 with hlt|he|hlt
    · have hm:leP A (A.mul n (A.succ q)) (A.mul n q0):=
        mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
      rw [C.mulS] at hm
      exact False.elim (lt_not_le A C _ _ h.2 (le_trans A C _ _ _ hm hb.1))
    · exact he
    · have hm:leP A (A.mul n (A.succ q0)) (A.mul n q):=
        mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
      exact False.elim (lt_not_le A C _ _ hb.2 (le_trans A C _ _ _ hm h.1))
  · rintro rfl
    rw [C.mulS] at hb
    exact hb

#print axioms divisionD_exact
#print axioms div_exists
#print axioms div_unique
#print axioms intended_div_graph
#print axioms remainder_unique
#print axioms quotient_range
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PAExpansion2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

-- Definitional expansion of the bare Peano carrier. The original
-- auxiliary le/lt/rem fields are ignored; order and remainder derived.
noncomputable def expanded (C:Core A) : Arithmetic where
  α:=A.α
  zero:=A.zero
  succ:=A.succ
  add:=A.add
  mul:=A.mul
  le:=leP A
  lt:=ltP A
  rem:=intendedRem A C

theorem teval_expanded (C:Core A) (ρ:A.Env) (t:PATerm) :
    teval (expanded A C) ρ t=teval A ρ t := by
  induction t <;> simp_all [Arithmetic.teval,expanded]

theorem feval_expanded (C:Core A) (ρ:A.Env) (p:DFormula) :
    feval (expanded A C) ρ p↔feval A ρ p := by
  induction p generalizing ρ with
  | eq s t=>simp [Arithmetic.feval,teval_expanded]
  | neg p ih=>simp [Arithmetic.feval,ih]
  | imp p q ih jh=>simp [Arithmetic.feval,ih,jh]
  | all p ih=>simp only [Arithmetic.feval]; exact forall_congr' (fun x=>ih (push x ρ))
  | ex p ih=>simp only [Arithmetic.feval]; exact exists_congr (fun x=>ih (push x ρ))

theorem expanded_induction (C:Core A) : (expanded A C).Induction := by
  intro f ρ hb hs x
  apply (feval_expanded A C (push x ρ) f).mpr
  have h0:feval A (push A.zero ρ) f :=
    (feval_expanded A C (push A.zero ρ) f).mp hb
  have step (y:A.α) (hy:feval A (push y ρ) f):feval A (push (A.succ y) ρ) f :=
    (feval_expanded A C (push (A.succ y) ρ) f).mp (hs y ((feval_expanded A C (push y ρ) f).mpr hy))
  exact C.induction f ρ h0 step x

theorem expanded_base (C:Core A) : (expanded A C).Base where
  zeroNeOne:=fun h=>C.noZero _ h.symm
  zeroLe:=zero_le A C
  reflLe:=le_refl A C
  notLtZero:=not_lt_zero A C
  ltSucc:=lt_succ_cases A C
  ltLe:=lt_le A
  succLe:=succ_le_lt A C
  leSucc:=le_succ_cases A C
  leDiff:=fun _ _=>Iff.rfl
  ltDiff:=fun _ _=>Iff.rfl
  succPos:=succ_pos A C
  remainder:=remainder_unique A C


theorem one_le_of_pos (C:Core A) (x:A.α) (hp:ltP A A.zero x) :
    leP A (oneA A) x :=(succ_le_lt A C _ _).mpr hp

theorem add_one (C:Core A) (x:A.α) : A.add x (oneA A)=A.succ x := by
  change A.add x (A.succ A.zero)=A.succ x
  rw [C.addS,C.add0]

end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PACong2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
variable (A : Arithmetic)

def Cong (C:Core A) (m x y:A.α) : Prop :=
  intendedRem A C x m=intendedRem A C y m

theorem rem_self (C:Core A) (x m:A.α) (hm:ltP A A.zero m) (h:ltP A x m) :
    intendedRem A C x m=x := by
  apply Eq.symm
  exact (remainder_unique A C x m x hm).mp ⟨⟨A.zero,by rw [C.mul0,zero_add A C]⟩,h⟩

theorem add_shuffle (C:Core A) (a b c d:A.α) :
    A.add (A.add a b) (A.add c d)=A.add (A.add a c) (A.add b d) := by
  rw [add_assoc A C,add_assoc A C,←add_assoc A C b c d,add_comm A C b c,add_assoc A C c b d]

theorem rem_shift (C:Core A) (x m k:A.α) (hm:ltP A A.zero m) :
    intendedRem A C (A.add x (A.mul m k)) m=intendedRem A C x m := by
  obtain ⟨he,hlt⟩:=intended_div_graph A C x m hm
  let q:=intendedDiv A C x m
  let r:=intendedRem A C x m
  apply Eq.symm
  apply (remainder_unique A C _ _ _ hm).mp
  refine ⟨⟨A.add q k,?_⟩,hlt⟩
  change A.add x (A.mul m k)=A.add (A.mul m (A.add q k)) r
  rw [mul_add A C,he]
  rw [add_assoc A C,add_comm A C r (A.mul m k),←add_assoc A C]

theorem cong_cross (C:Core A) (m x y:A.α) (hm:ltP A A.zero m) :
    Cong A C m x y ↔ ∃ u v,A.add x (A.mul m u)=A.add y (A.mul m v) := by
  constructor
  · intro h
    let q:=intendedDiv A C x m
    let q':=intendedDiv A C y m
    let r:=intendedRem A C x m
    obtain ⟨hx,_⟩:=intended_div_graph A C x m hm
    obtain ⟨hy,_⟩:=intended_div_graph A C y m hm
    change r=intendedRem A C y m at h
    rw [←h] at hy
    refine ⟨q',q,?_⟩
    rw [hx,hy,add_assoc A C,add_comm A C r (A.mul m q'),←add_assoc A C,
      add_comm A C (A.mul m q) (A.mul m q'),add_assoc A C,add_comm A C (A.mul m q) r,
      ←add_assoc A C]
  · rintro ⟨u,v,h⟩
    unfold Cong
    rw [←rem_shift A C x m u hm,←rem_shift A C y m v hm,h]

theorem cong_add (C:Core A) (m x y z w:A.α) (hm:ltP A A.zero m)
    (h1:Cong A C m x y) (h2:Cong A C m z w):
    Cong A C m (A.add x z) (A.add y w) := by
  obtain ⟨u,v,h⟩:=(cong_cross A C _ _ _ hm).mp h1
  obtain ⟨u',v',h'⟩:=(cong_cross A C _ _ _ hm).mp h2
  apply (cong_cross A C _ _ _ hm).mpr
  refine ⟨A.add u u',A.add v v',?_⟩
  rw [mul_add A C,mul_add A C,add_shuffle A C x z (A.mul m u) (A.mul m u'),h,h',
    add_shuffle A C y (A.mul m v) w (A.mul m v')]

theorem cong_cancel (C:Core A) (m x y z:A.α) (hm:ltP A A.zero m)
    (h:Cong A C m (A.add x z) (A.add y z)) : Cong A C m x y := by
  obtain ⟨u,v,he⟩:=(cong_cross A C _ _ _ hm).mp h
  rw [add_assoc A C,add_comm A C z (A.mul m u),←add_assoc A C,
    add_assoc A C y z _,add_comm A C z (A.mul m v),←add_assoc A C] at he
  exact (cong_cross A C _ _ _ hm).mpr ⟨u,v,add_cancel_right A C _ _ _ he⟩

theorem cong_mul_right (C:Core A) (m x y z:A.α) (hm:ltP A A.zero m)
    (h:Cong A C m x y) : Cong A C m (A.mul x z) (A.mul y z) := by
  obtain ⟨u,v,he⟩:=(cong_cross A C _ _ _ hm).mp h
  apply (cong_cross A C _ _ _ hm).mpr
  refine ⟨A.mul u z,A.mul v z,?_⟩
  rw [←mul_assoc A C,←mul_assoc A C,←add_mul A C,←add_mul A C,he]

theorem cong_mul (C:Core A) (m x y z w:A.α) (hm:ltP A A.zero m)
    (h1:Cong A C m x y) (h2:Cong A C m z w) :
    Cong A C m (A.mul x z) (A.mul y w) := by
  have h:=cong_mul_right A C m x y z hm h1
  have h':=cong_mul_right A C m z w y hm h2
  rw [mul_comm A C z y,mul_comm A C w y] at h'
  exact h.trans h'

theorem mod_mul_zero (C:Core A) (m k:A.α) (hm:ltP A A.zero m) :
    Cong A C m (A.mul m k) A.zero := by
  unfold Cong
  simpa only [zero_add A C] using rem_shift A C A.zero m k hm

theorem rem_le (C:Core A) (x m:A.α) (hm:ltP A A.zero m) :
    leP A (intendedRem A C x m) x := by
  obtain ⟨h,_⟩:=intended_div_graph A C x m hm
  refine ⟨A.mul m (intendedDiv A C x m),?_⟩
  rw [add_comm A C]
  exact h.symm

theorem rem_divisor (C:Core A) (x m n:A.α)
    (hm:ltP A A.zero m) (hn:ltP A A.zero n) (hd:∃ d,m=A.mul n d) :
    intendedRem A C (intendedRem A C x m) n=intendedRem A C x n := by
  obtain ⟨d,hd⟩:=hd
  obtain ⟨h,_⟩:=intended_div_graph A C x m hm
  let q:=intendedDiv A C x m
  let r:=intendedRem A C x m
  have he:x=A.add r (A.mul n (A.mul d q)) := by
    change x=A.add r (A.mul n (A.mul d q))
    rw [←mul_assoc A C,←hd,add_comm A C]
    exact h
  calc intendedRem A C r n = intendedRem A C (A.add r (A.mul n (A.mul d q))) n := (rem_shift A C _ _ _ hn).symm
       _ = intendedRem A C x n := congrArg (fun y=>intendedRem A C y n) he.symm

#print axioms cong_cross
#print axioms cong_add
#print axioms cong_cancel
#print axioms cong_mul
#print axioms rem_divisor
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PAChinese2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
variable (A : Arithmetic)

def Coprime (m n:A.α) : Prop :=
  ∃ u v,A.mul u m=A.succ (A.mul v n)∨A.mul v n=A.succ (A.mul u m)

def modAt (b i:A.α) : A.α := A.succ (A.mul (A.succ i) b)

theorem one_mul (C:Core A) (x:A.α) : A.mul (oneA A) x=x := by
  change A.mul (A.succ A.zero) x=x
  rw [mul_comm A C,mul_one A C]

theorem succ_add_one (C:Core A) (x:A.α) : A.succ x=A.add x (oneA A) :=
  (add_one A C x).symm

theorem cop_one (C:Core A) (m:A.α) : Coprime A (oneA A) m := by
  refine ⟨oneA A,A.zero,Or.inl ?_⟩
  rw [one_mul A C,zero_mul A C]
  rfl

theorem neg_inverse (C:Core A) (n a u:A.α) (hn:ltP A A.zero n)
    (h:Cong A C n (A.add (A.mul u a) (oneA A)) A.zero) :
    ∃ v,Cong A C n (A.mul v a) (oneA A) := by
  obtain ⟨w,hw⟩:=show ltP A A.zero n from hn
  rw [zero_add A C] at hw
  refine ⟨A.mul w u,?_⟩
  apply cong_cancel A C n _ _ (A.mul u a) hn
  have he : A.add (A.mul (A.mul w u) a) (A.mul u a)=A.mul n (A.mul u a) := by
    rw [←hw,succ_add_one A C,add_mul A C,one_mul A C,mul_assoc A C]
  rw [he,add_comm A C (oneA A)]
  exact (mod_mul_zero A C _ _ hn).trans h.symm

theorem inverse_of_cop (C:Core A) (m n:A.α) (hn:ltP A A.zero n)
    (h:Coprime A m n) : ∃ u,Cong A C n (A.mul u m) (oneA A) := by
  obtain ⟨u,v,h⟩:=h
  rcases h with h|h
  · refine ⟨u,?_⟩
    rw [h,succ_add_one A C]
    have hh:Cong A C n (A.mul v n) A.zero := by
      rw [mul_comm A C v n]
      exact mod_mul_zero A C _ _ hn
    have he:=cong_add A C n _ _ (oneA A) (oneA A) hn hh rfl
    simpa only [zero_add A C] using he
  · have he:Cong A C n (A.add (A.mul u m) (oneA A)) A.zero := by
      rw [←succ_add_one A C,←h,mul_comm A C v n]
      exact mod_mul_zero A C _ _ hn
    exact neg_inverse A C n m u hn he

theorem cop_of_inverse (C:Core A) (m n u:A.α) (hn:ltP A A.zero n)
    (h:Cong A C n (A.mul u m) (oneA A)) : Coprime A m n := by
  have hle:leP A (oneA A) n:=one_le_of_pos A C n hn
  rcases (le_lt_or_eq A C _ _).mp hle with hc|hc
  · unfold Cong at h
    rw [rem_self A C _ _ hn hc] at h
    have hh: (∃ q,A.mul u m=A.add (A.mul n q) (oneA A))∧ltP A (oneA A) n :=
      (remainder_unique A C _ _ _ hn).mpr h.symm
    obtain ⟨⟨q,hq⟩,_⟩:=hh
    refine ⟨u,q,Or.inl ?_⟩
    rw [hq,succ_add_one A C,mul_comm A C n q]
  · subst n
    refine ⟨A.zero,oneA A,Or.inr ?_⟩
    rw [zero_mul A C,one_mul A C]
    rfl

theorem inverse_product (C:Core A) (n a b u v:A.α) (hn:ltP A A.zero n)
    (ha:Cong A C n (A.mul u a) (oneA A))
    (hb:Cong A C n (A.mul v b) (oneA A)):
    Cong A C n (A.mul (A.mul u v) (A.mul a b)) (oneA A) := by
  have hh:=cong_mul A C n _ _ _ _ hn ha hb
  rw [one_mul A C] at hh
  have he : A.mul (A.mul u v) (A.mul a b)=A.mul (A.mul u a) (A.mul v b) := by
    rw [mul_assoc A C,mul_assoc A C,←mul_assoc A C v a b,mul_comm A C v a,mul_assoc A C a v b]
  rwa [he]

theorem cop_mul (C:Core A) (a b c:A.α) (hc:ltP A A.zero c)
    (ha:Coprime A a c) (hb:Coprime A b c) : Coprime A (A.mul a b) c := by
  obtain ⟨u,hu⟩:=inverse_of_cop A C _ _ hc ha
  obtain ⟨v,hv⟩:=inverse_of_cop A C _ _ hc hb
  exact cop_of_inverse A C _ _ _ hc (inverse_product A C _ _ _ _ _ hc hu hv)

theorem crt2 (C:Core A) (m n r s:A.α) (hm:ltP A A.zero m) (hn:ltP A A.zero n)
    (hc:Coprime A m n) :
    ∃ z,Cong A C m z r∧Cong A C n z s := by
  obtain ⟨u,hu⟩:=inverse_of_cop A C m n hn hc
  obtain ⟨w,hw⟩:=show ltP A A.zero n from hn
  rw [zero_add A C] at hw
  let t:=A.add s (A.mul w r)
  let z:=A.add r (A.mul (A.mul u m) t)
  refine ⟨z,?_,?_⟩
  · have hz : A.mul (A.mul u m) t=A.mul m (A.mul u t) := by
      rw [mul_comm A C u m,mul_assoc A C]
    have hh:Cong A C m (A.mul (A.mul u m) t) A.zero := by
      rw [hz]; exact mod_mul_zero A C _ _ hm
    have he:=cong_add A C m r r _ A.zero hm rfl hh
    simpa only [C.add0] using he
  · have hh:=cong_mul A C n _ _ t t hn hu rfl
    rw [one_mul A C] at hh
    have he:=cong_add A C n r r _ _ hn rfl hh
    change Cong A C n z (A.add r t) at he
    have hz : A.add r t=A.add s (A.mul n r) := by
      unfold t
      rw [←hw,succ_add_one A C,add_mul A C,one_mul A C]
      rw [←add_assoc A C r s _,add_comm A C r s,add_assoc A C s r _,add_comm A C r (A.mul w r)]
    have hm':=cong_add A C n s s (A.mul n r) A.zero hn rfl (mod_mul_zero A C _ _ hn)
    rw [hz] at he
    rw [C.add0] at hm'
    exact he.trans hm'

theorem modAt_add (C:Core A) (b i d:A.α) :
    modAt A b (A.add i d)=A.add (modAt A b i) (A.mul d b) := by
  unfold modAt
  have he : A.succ (A.add i d)=A.add (A.succ i) d := by
    rw [succ_add_one A C,succ_add_one A C,add_assoc A C,add_comm A C d (oneA A),←add_assoc A C]
  rw [he,add_mul A C,succ_add_one A C,succ_add_one A C,add_assoc A C,
    add_comm A C (A.mul d b) (oneA A),←add_assoc A C]
  rw [succ_add_one A C]

theorem moduli_cop (C:Core A) (b i j d:A.α)
    (he:A.add i d=j) (hd:∃ q,b=A.mul d q) :
    Coprime A (modAt A b i) (modAt A b j) := by
  let m:=modAt A b j
  have hm:ltP A A.zero m:=succ_pos A C _
  have hc:Coprime A b m:=by
    refine ⟨A.succ j,oneA A,Or.inr ?_⟩
    rw [one_mul A C]
    rfl
  obtain ⟨u,hu⟩:=inverse_of_cop A C b m hm hc
  obtain ⟨q,hq⟩:=hd
  have hdInv:Cong A C m (A.mul (A.mul u q) d) (oneA A) := by
    rw [mul_assoc A C,mul_comm A C q d,←hq]
    exact hu
  let w:=A.mul (A.mul u q) u
  have hdb:Cong A C m (A.mul w (A.mul d b)) (oneA A) :=
    inverse_product A C m d b (A.mul u q) u hm hdInv hu
  have heq:A.add (modAt A b i) (A.mul d b)=m := by
    change _=modAt A b j
    rw [←he,modAt_add A C]
  have hzero:Cong A C m (A.add (A.mul w (modAt A b i)) (A.mul w (A.mul d b))) A.zero := by
    rw [←mul_add A C,heq,mul_comm A C w m]
    exact mod_mul_zero A C _ _ hm
  have hone:=cong_add A C m (A.mul w (modAt A b i)) _ _ _ hm rfl hdb
  have hneg:Cong A C m (A.add (A.mul w (modAt A b i)) (oneA A)) A.zero :=
    hone.symm.trans hzero
  obtain ⟨v,hv⟩:=neg_inverse A C m (modAt A b i) w hm hneg
  exact cop_of_inverse A C _ _ _ hm hv

#print axioms inverse_of_cop
#print axioms cop_of_inverse
#print axioms cop_mul
#print axioms crt2
#print axioms moduli_cop
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PABetaCommon2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (teval feval push beta)
variable (A : Arithmetic)

def Dvd (d x:A.α) : Prop := ∃ q,x=A.mul d q

def dvdD (d x:PATerm) : DFormula :=
  .ex (.eq (liftT x) (.mul (liftT d) (.var 0)))

theorem dvdD_internal (C:Core A) (ρ:A.Env) (d x:PATerm) :
    feval (expanded A C) ρ (dvdD d x)↔Dvd A (teval (expanded A C) ρ d) (teval (expanded A C) ρ x) := by
  change (∃ q,teval (expanded A C) (push q ρ) (liftT x)=
    A.mul (teval (expanded A C) (push q ρ) (liftT d)) q)↔_
  simp only [Arithmetic.liftT_eval]
  rfl

def copD (m n:PATerm) : DFormula :=
  .ex (.ex (dor
    (.eq (.mul (.var 1) (liftT (liftT m))) (.succ (.mul (.var 0) (liftT (liftT n)))))
    (.eq (.mul (.var 0) (liftT (liftT n))) (.succ (.mul (.var 1) (liftT (liftT m)))))))

theorem copD_internal (C:Core A) (ρ:A.Env) (m n:PATerm) :
    feval (expanded A C) ρ (copD m n)↔Coprime A (teval (expanded A C) ρ m) (teval (expanded A C) ρ n) := by
  change (∃ u v,feval (expanded A C) (push v (push u ρ)) (dor _ _))↔_
  constructor
  · rintro ⟨u,v,h⟩
    rw [Arithmetic.dor_eval] at h
    refine ⟨u,v,?_⟩
    simpa only [Arithmetic.feval,Arithmetic.teval,push,Arithmetic.liftT_eval] using h
  · rintro ⟨u,v,h⟩
    refine ⟨u,v,?_⟩
    rw [Arithmetic.dor_eval]
    simpa only [Arithmetic.feval,Arithmetic.teval,push,Arithmetic.liftT_eval] using h

def modAtT (b i:PATerm) : PATerm := .succ (.mul (.succ i) b)

theorem dvd_mul_right (C:Core A) (d x y:A.α) (h:Dvd A d x) :
    Dvd A d (A.mul x y) := by
  obtain ⟨q,rfl⟩:=h
  exact ⟨A.mul q y,mul_assoc A C _ _ _⟩
theorem dvd_mul_new (C:Core A) (x y:A.α) : Dvd A y (A.mul x y) :=
  ⟨x,mul_comm A C _ _⟩

def commonD : DFormula :=
  .ex (dand (dlt (.var 2) (.var 0))
    (dallBelow (.succ (.var 1))
      (.imp (dlt .zero (.var 0)) (dvdD (.var 0) (.var 1)))))

theorem commonD_internal (C:Core A) (ρ:A.Env) :
    feval (expanded A C) ρ commonD ↔ ∃ b,ltP A (ρ 1) b ∧
      ∀ d,leP A d (ρ 0)→ltP A A.zero d→Dvd A d b := by
  let H:=expanded_base A C
  change (∃ b,feval (expanded A C) (push b ρ) (dand _ _))↔_
  constructor
  · rintro ⟨b,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,Arithmetic.dallBelow_eval _ H] at h
    refine ⟨b,h.1,?_⟩
    intro d hd hp
    have hh:=h.2 d ((lt_succ_le A C _ _).mpr hd)
    change (feval (expanded A C) (push d (push b ρ)) (dlt .zero (.var 0))→
      feval (expanded A C) (push d (push b ρ)) (dvdD (.var 0) (.var 1))) at hh
    rw [Arithmetic.dlt_eval _ H,dvdD_internal A C] at hh
    exact hh hp
  · rintro ⟨b,hb,hdiv⟩
    refine ⟨b,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,Arithmetic.dallBelow_eval _ H]
    refine ⟨hb,?_⟩
    intro d hd
    change (feval (expanded A C) (push d (push b ρ)) (dlt .zero (.var 0))→
      feval (expanded A C) (push d (push b ρ)) (dvdD (.var 0) (.var 1)))
    rw [Arithmetic.dlt_eval _ H,dvdD_internal A C]
    exact hdiv _ ((lt_succ_le A C _ _).mp hd)

theorem common_multiple (C:Core A) (n U:A.α) :
    ∃ b,ltP A U b∧∀ d,leP A d n→ltP A A.zero d→Dvd A d b := by
  let ρ:=env1 A U
  have hs:∀ i,feval (expanded A C) (push i ρ) commonD↔∃ b,ltP A U b∧
      ∀ d,leP A d i→ltP A A.zero d→Dvd A d b :=
    fun i=>commonD_internal A C _
  have hb:feval (expanded A C) (push A.zero ρ) commonD := by
    apply (hs _).mpr
    refine ⟨A.succ U,lt_self_succ A C _,?_⟩
    intro d hd hp
    exact False.elim (not_lt_zero A C _ (lt_le_trans A C _ _ _ hp hd))
  have step (i:A.α) (hi:feval (expanded A C) (push i ρ) commonD):
      feval (expanded A C) (push (A.succ i) ρ) commonD := by
    obtain ⟨b,hb,hdiv⟩:=(hs i).mp hi
    apply (hs _).mpr
    have hmul:=mul_mono_left A C (oneA A) (A.succ i) b (one_le_of_pos A C _ (succ_pos A C _))
    change leP A (A.mul b (A.succ A.zero)) (A.mul b (A.succ i)) at hmul
    rw [mul_one A C] at hmul
    refine ⟨A.mul b (A.succ i),lt_le_trans A C _ _ _ hb hmul,?_⟩
    intro d hd hp
    rcases (le_succ_cases A C _ _).mp hd with hle|he
    · exact dvd_mul_right A C _ _ _ (hdiv _ hle hp)
    · subst d
      exact dvd_mul_new A C _ _
  exact (hs n).mp (expanded_induction A C commonD ρ hb step n)

theorem modAt_gt (C:Core A) (b i:A.α) : ltP A b (modAt A b i) := by
  have hm:=mul_mono_left A C (oneA A) (A.succ i) b (one_le_of_pos A C _ (succ_pos A C _))
  change leP A (A.mul b (A.succ A.zero)) (A.mul b (A.succ i)) at hm
  rw [mul_one A C,mul_comm A C b (A.succ i)] at hm
  exact le_lt_trans A C _ _ _ hm (lt_self_succ A C _)

theorem beta_residue_bounded (C:Core A) (a b i:A.α) :
    leP A (beta (expanded A C) a b i) a :=
  rem_le A C _ _ (succ_pos A C _)

#print axioms copD_internal
#print axioms commonD_internal
#print axioms common_multiple
#print axioms modAt_gt
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2521_C2528/L2525/PABetaFinal2525.lean
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (teval feval push beta)
variable (A : Arithmetic)

-- Actual pure formula used for finite CRT induction. k,N,B,a,b free.
def rosterD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (.ex (dand (dand
      (dlt .zero (.var 0))
      (dallBelow (.var 2)
        (dand (dvdD (modAtT (.var 5) (.var 0)) (.var 1))
          (.ex (dand
            (dbeta (.var 3) (.var 6) (.var 1) (.var 0))
            (dbeta (.var 7) (.var 8) (.var 1) (.var 0)))))))
      (dallBelow (.succ (.var 3))
        (.imp (dle (.var 3) (.var 0))
          (copD (.var 1) (modAtT (.var 5) (.var 0))))))))

def RosterBody (C:Core A) (N B a b k r M:A.α) : Prop :=
  ltP A A.zero M ∧
    (∀ i,ltP A i k→Dvd A (modAt A B i) M∧
      beta (expanded A C) r B i=beta (expanded A C) a b i) ∧
    (∀ i,ltP A i (A.succ N)→leP A k i→Coprime A M (modAt A B i))

theorem rosterD_internal (C:Core A) (ρ:A.Env) :
    feval (expanded A C) ρ rosterD↔
      (leP A (ρ 0) (ρ 1)→∃ r M,RosterBody A C (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0) r M) := by
  let H:=expanded_base A C
  unfold rosterD
  change (feval (expanded A C) ρ (dle _ _)→∃ r M,feval (expanded A C) (push M (push r ρ)) (dand (dand _ _) _))↔_
  rw [Arithmetic.dle_eval _ H]
  constructor
  · intro h hk
    obtain ⟨r,M,hh⟩:=h hk
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,
      Arithmetic.dallBelow_eval _ H,Arithmetic.dallBelow_eval _ H] at hh
    obtain ⟨⟨hm,hpast⟩,hfuture⟩:=hh
    refine ⟨r,M,hm,?_,?_⟩
    · intro i hi
      have hx:=hpast i hi
      rw [Arithmetic.dand_eval,dvdD_internal A C] at hx
      obtain ⟨hd,⟨v,hv⟩⟩:=hx
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval _ H,Arithmetic.dbeta_eval _ H] at hv
      exact ⟨hd,hv.1.symm.trans hv.2⟩
    · intro i hi hik
      have hf:=hfuture i hi
      change feval (expanded A C) (push i (push M (push r ρ))) (dle (.var 3) (.var 0))→
        feval (expanded A C) (push i (push M (push r ρ))) (copD (.var 1) (modAtT (.var 5) (.var 0))) at hf
      rw [Arithmetic.dle_eval _ H,copD_internal A C] at hf
      exact hf hik
  · intro h hk
    obtain ⟨r,M,hm,hpast,hfuture⟩:=h hk
    refine ⟨r,M,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,
      Arithmetic.dallBelow_eval _ H,Arithmetic.dallBelow_eval _ H]
    refine ⟨⟨hm,?_⟩,?_⟩
    · intro i hi
      obtain ⟨hd,he⟩:=hpast i hi
      rw [Arithmetic.dand_eval,dvdD_internal A C]
      refine ⟨hd,beta (expanded A C) r (ρ 2) i,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval _ H,Arithmetic.dbeta_eval _ H]
      exact ⟨rfl,he⟩
    · intro i hi
      change feval (expanded A C) (push i (push M (push r ρ))) (dle (.var 3) (.var 0))→
        feval (expanded A C) (push i (push M (push r ρ))) (copD (.var 1) (modAtT (.var 5) (.var 0)))
      rw [Arithmetic.dle_eval _ H,copD_internal A C]
      exact hfuture i hi

theorem modAt_pos (C:Core A) (b i:A.α) : ltP A A.zero (modAt A b i) :=
  succ_pos A C _

theorem common_moduli_cop (C:Core A) (N B i j:A.α)
    (hdiv:∀ d,leP A d N→ltP A A.zero d→Dvd A d B)
    (hi:ltP A i j) (hj:leP A j N) :
    Coprime A (modAt A B i) (modAt A B j) := by
  obtain ⟨d,hd⟩:=hi
  have hdp:ltP A A.zero (A.succ d):=succ_pos A C _
  have hdl:leP A (A.succ d) N:=by
    have hl:=add_ge_right A C i (A.succ d)
    rw [hd] at hl
    exact le_trans A C _ _ _ hl hj
  exact moduli_cop A C B i j (A.succ d) hd (hdiv _ hdl hdp)

theorem old_residue_lt (C:Core A) (a b B i:A.α) (h:ltP A a B) :
    ltP A (beta (expanded A C) a b i) (modAt A B i) :=
  lt_trans A C _ _ _
    (le_lt_trans A C _ _ _ (beta_residue_bounded A C _ _ _) h)
    (modAt_gt A C _ _)

theorem roster_base (C:Core A) (N B a b:A.α) :
    ∃ r M,RosterBody A C N B a b A.zero r M := by
  refine ⟨A.zero,A.succ A.zero,succ_pos A C _,?_,?_⟩
  · intro i hi
    exact False.elim (not_lt_zero A C _ hi)
  · intro i _ _
    exact cop_one A C _

theorem preserve_residue (C:Core A) (r s M B i:A.α)
    (hm:ltP A A.zero M) (hd:Dvd A (modAt A B i) M) (he:Cong A C M r s) :
    beta (expanded A C) r B i=beta (expanded A C) s B i := by
  change intendedRem A C r (modAt A B i)=intendedRem A C s (modAt A B i)
  have hp:=modAt_pos A C B i
  unfold Cong at he
  rw [←rem_divisor A C r M (modAt A B i) hm hp hd,he,
    rem_divisor A C s M (modAt A B i) hm hp hd]

theorem roster_extend (C:Core A) (N B a b k r M:A.α)
    (hdiv:∀ d,leP A d N→ltP A A.zero d→Dvd A d B)
    (hbig:ltP A a B) (hk:ltP A k N) (h:RosterBody A C N B a b k r M) :
    ∃ s M',RosterBody A C N B a b (A.succ k) s M' := by
  obtain ⟨hm,hpast,hfuture⟩:=h
  let m:=modAt A B k
  have hmp:ltP A A.zero m:=modAt_pos A C B k
  have hc:Coprime A M m:=hfuture k ((lt_succ_le A C _ _).mpr (lt_le A _ _ hk)) (le_refl A C _)
  obtain ⟨s,hsM,hsm⟩:=crt2 A C M m r (beta (expanded A C) a b k) hm hmp hc
  have hself:intendedRem A C (beta (expanded A C) a b k) m=beta (expanded A C) a b k :=
    rem_self A C _ _ hmp (old_residue_lt A C a b B k hbig)
  refine ⟨s,A.mul M m,positive_mul A C _ _ hm hmp,?_,?_⟩
  · intro i hi
    rcases (lt_succ_cases A C i k).mp hi with hlt|he
    · obtain ⟨hd,he⟩:=hpast _ hlt
      exact ⟨dvd_mul_right A C _ _ _ hd,(preserve_residue A C s r M B i hm hd hsM).trans he⟩
    · subst i
      exact ⟨dvd_mul_new A C _ _,hsm.trans hself⟩
  · intro i hi hik
    have hki:ltP A k i:=(succ_le_lt A C _ _).mp hik
    exact cop_mul A C M m _ (modAt_pos A C _ _)
      (hfuture _ hi (lt_le A _ _ hki))
      (common_moduli_cop A C N B k i hdiv hki ((lt_succ_le A C _ _).mp hi))

def rosterEnv (N B a b:A.α) : A.Env
  | 0=>N
  | 1=>B
  | 2=>a
  | 3=>b
  | _=>A.zero

theorem finite_crt_old_rows (C:Core A) (N B a b:A.α)
    (hdiv:∀ d,leP A d N→ltP A A.zero d→Dvd A d B)
    (hbig:ltP A a B) :
    ∃ r M,RosterBody A C N B a b N r M := by
  let ρ:=rosterEnv A N B a b
  have hs:∀ k,feval (expanded A C) (push k ρ) rosterD↔
      (leP A k N→∃ r M,RosterBody A C N B a b k r M) :=
    fun k=>rosterD_internal A C _
  have hb:feval (expanded A C) (push A.zero ρ) rosterD :=
    (hs _).mpr (fun _=>roster_base A C N B a b)
  have step (k:A.α) (hk:feval (expanded A C) (push k ρ) rosterD):
      feval (expanded A C) (push (A.succ k) ρ) rosterD := by
    apply (hs _).mpr
    intro hle
    have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hle
    obtain ⟨r,M,hr⟩:=(hs k).mp hk (lt_le A _ _ hlt)
    exact roster_extend A C N B a b k r M hdiv hbig hlt hr
  exact (hs N).mp (expanded_induction A C rosterD ρ hb step N) (le_refl A C _)

-- THE ENTIRE BETA EXTENSION INTERFACE FROM BARE PA.
theorem expanded_beta (C:Core A) : (expanded A C).BetaExtend where
  singleton := by
    intro x
    refine ⟨x,x,?_⟩
    exact rem_self A C _ _ (modAt_pos A C _ _) (modAt_gt A C _ _)
  append := by
    intro a b n x
    let N:=A.succ n
    obtain ⟨B,hB,hdiv⟩:=common_multiple A C N (A.add a x)
    have ha:ltP A a B:=le_lt_trans A C _ _ _ (add_ge_left A _ _) hB
    have hx:ltP A x B:=le_lt_trans A C _ _ _ (add_ge_right A C _ _) hB
    obtain ⟨r,M,hm,hpast,hfuture⟩:=finite_crt_old_rows A C N B a b hdiv ha
    let m:=modAt A B N
    have hmp:ltP A A.zero m:=modAt_pos A C _ _
    have hc:Coprime A M m:=hfuture _ (lt_self_succ A C _) (le_refl A C _)
    obtain ⟨s,hsM,hsm⟩:=crt2 A C M m r x hm hmp hc
    have hsx:intendedRem A C x m=x:=rem_self A C _ _ hmp (lt_trans A C _ _ _ hx (modAt_gt A C _ _))
    refine ⟨s,B,?_,hsm.trans hsx⟩
    intro i hi
    obtain ⟨hd,he⟩:=hpast _ ((lt_succ_le A C _ _).mpr hi)
    exact (preserve_residue A C s r M B i hm hd hsM).trans he

#print axioms rosterD_internal
#print axioms finite_crt_old_rows
#print axioms expanded_beta
end ATG.PAResearch.L2525

-- EXACT DECLARATIONS FROM C2529_C2536/L2533/FiniteChoice2533.lean
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic)

-- A literal formula for collecting witnesses into one internal β-sequence.
-- f has free witness slot 0, index slot 1 and remaining parameters.
def shifted : TS
  | 0=>.var 0
  | 1=>.var 1
  | n+2=>.var (n+6)

def collectD (f:DFormula) : DFormula :=
  .imp (dle (.var 0) (.var 1)) (.ex (.ex
    (dallBelow (.var 2) (.ex
      (dand (dbeta (.var 3) (.var 2) (.var 1) (.var 0))
      (substF shifted f))))))

theorem collectD_eval (H:A.Base) (f:DFormula) (n k:A.α) (ρ:A.Env) :
    feval A (push k (push n ρ)) (collectD f) ↔
      (A.le k n → ∃a b,∀j,A.lt j k →
         feval A (push (beta A a b j) (push j ρ)) f) := by
  unfold collectD
  change (feval A _ (dle (.var 0) (.var 1))→∃a b,
    feval A (push b (push a (push k (push n ρ)))) (dallBelow _ _))↔_
  rw [Arithmetic.dle_eval A H]
  have h (a b:A.α) :
      feval A (push b (push a (push k (push n ρ)))) (dallBelow (.var 2)
        (.ex (dand (dbeta (.var 3) (.var 2) (.var 1) (.var 0)) (substF shifted f)))) ↔
      ∀ j,A.lt j k → feval A (push (beta A a b j) (push j ρ)) f := by
    rw [Arithmetic.dallBelow_eval A H]
    constructor
    · intro h j hj
      obtain ⟨w,hw⟩:=h j hj
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H,Arithmetic.substF_eval] at hw
      have hw1 : w=beta A a b j:=hw.1
      have he : Arithmetic.envT A (push w (push j (push b (push a (push k (push n ρ)))))) shifted =
        push w (push j ρ) := by
        funext i
        rcases i with _|_|i <;> rfl
      rw [he,hw1] at hw
      exact hw.2
    · intro h j hj
      refine ⟨beta A a b j,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval A H,Arithmetic.substF_eval]
      have he : Arithmetic.envT A (push (beta A a b j) (push j (push b (push a (push k (push n ρ)))))) shifted =
        push (beta A a b j) (push j ρ) := by
        funext i; rcases i with _|_|i <;> rfl
      rw [he]
      exact ⟨rfl,h j hj⟩
  simp only [h]
  rfl

-- Actual internal, possibly nonstandard-length simultaneous witness collection.
theorem collect_internal (H:A.Base) (B:A.BetaExtend) (I:A.Induction)
    (pred:∀k,k≠A.zero→∃l,k=A.succ l)
    (f:DFormula) (ρ:A.Env) (n:A.α)
    (total:∀i,A.lt i n→∃w,feval A (push w (push i ρ)) f) :
    ∃a b,∀i,A.lt i n→feval A (push (beta A a b i) (push i ρ)) f := by
  have hb:feval A (push A.zero (push n ρ)) (collectD f) := by
    apply (collectD_eval A H f n _ ρ).mpr
    intro _; exact ⟨A.zero,A.zero,fun j hj=>False.elim (H.notLtZero j hj)⟩
  have step (k:A.α) (hk:feval A (push k (push n ρ)) (collectD f)) :
      feval A (push (A.succ k) (push n ρ)) (collectD f) := by
    apply (collectD_eval A H f n _ ρ).mpr
    intro hkn
    have hlt: A.lt k n := (H.succLe _ _).mp hkn
    obtain ⟨a,b,hab⟩:=(collectD_eval A H f n k ρ).mp hk (H.ltLe _ _ hlt)
    obtain ⟨w,hw⟩:=total k hlt
    -- B.append writes at successor, so use an inclusive sequence index.
    -- For k=0 initialize, otherwise append after its actual predecessor.
    by_cases h0:k=A.zero
    · subst k
      obtain ⟨c,d,hcd⟩:=B.singleton w
      refine ⟨c,d,?_⟩
      intro j hj
      rcases (H.ltSucc _ _).mp hj with hbad|rfl
      · exact False.elim (H.notLtZero _ hbad)
      · rw [hcd]; exact hw
    · obtain ⟨l,hl⟩:=pred k h0
      obtain ⟨c,d,hprev,hnew⟩:=B.append a b l w
      refine ⟨c,d,?_⟩
      intro j hj
      rcases (H.ltSucc _ _).mp hj with hjlt|rfl
      · rw [hl] at hjlt
        have hjle:A.le j l := by
          rcases (H.ltSucc _ _).mp hjlt with h|h
          · exact H.ltLe _ _ h
          · rw [h]; exact H.reflLe _
        rw [hprev _ hjle]
        exact hab _ (hl.symm ▸ hjlt)
      · rw [hl,hnew]; rw [hl] at hw; exact hw
  exact (collectD_eval A H f n n ρ).mp (I (collectD f) (push n ρ) hb step n) (H.reflLe n)

theorem actual_PA_collect (P:ModelsPA A) (f:DFormula) (ρ:A.Env) (n:A.α)
    (total:∀i,ltP A i n→∃w,feval A (push w (push i ρ)) f) :
    ∃a b,∀i,ltP A i n→feval A
      (push (beta (expanded A (core_of_literal_PA A P)) a b i) (push i ρ)) f := by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  have hT : ∀i,E.lt i n→∃w,feval E (push w (push i ρ)) f := by
    intro i hi
    obtain ⟨w,hw⟩:=total i hi
    exact ⟨w,(feval_expanded A C _ _).mpr hw⟩
  obtain ⟨a,b,h⟩:=collect_internal E (expanded_base A C) (expanded_beta A C)
    (expanded_induction A C) (fun k hk=>(zero_or_succ A C k).resolve_left hk) f ρ n hT
  exact ⟨a,b,fun i hi=>(feval_expanded A C _ _).mp (h i hi)⟩

#print axioms collectD_eval
#print axioms collect_internal
#print axioms actual_PA_collect
end ATG.PAResearch.L2533

-- EXACT DECLARATIONS FROM C2537_C2544/L2541/Power2541.lean
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- Literal primitive-recursive exponentiation history, with variable
-- possibly nonstandard internal exponent. No exponentiation symbol.
def powD : DFormula :=
  .ex (.ex (dand (dbeta (.var 1) (.var 0) .zero (.succ .zero))
    (dallBelow (.var 2) (.ex (.ex
      (dand (dand (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
                  (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0)))
            (.eq (.var 0) (.mul (.var 6) (.var 1)))))))))

def PowSeq (b d a c:A.α) : Prop :=
  beta E a c A.zero=oneA A ∧
  ∀i,ltP A i d→beta E a c (A.succ i)=A.mul b (beta E a c i)

theorem powD_eval (b d:A.α) :
    feval E (push d (fun _=>b)) powD ↔ ∃ a c,PowSeq A P b d a c := by
  unfold powD PowSeq
  change (∃ a c,feval E (push c (push a (push d (fun _=>b)))) (dand _ _)) ↔ _
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨a,c,h0,h⟩
    refine ⟨a,c,h0.symm,?_⟩
    intro i hi
    obtain ⟨u,v,hv⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hv
    have hu : u=beta E a c i := hv.1.1
    have hv':v=beta E a c (A.succ i):=hv.1.2
    have he:v=A.mul b u:=hv.2
    rw [←hv',he,hu]
  · rintro ⟨a,c,h0,h⟩
    refine ⟨a,c,h0.symm,?_⟩
    intro i hi
    refine ⟨beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨⟨rfl,rfl⟩,h i hi⟩

theorem actual_pow_total (b d:A.α) : ∃a c,PowSeq A P b d a c := by
  obtain ⟨a,c,h⟩:=(B).singleton (oneA A)
  have hb:feval E (push A.zero (fun _=>b)) powD :=
    (powD_eval A P b _).mpr ⟨a,c,h,fun i hi=>False.elim (not_lt_zero A C0 i hi)⟩
  have hs (k:A.α) (hk:feval E (push k (fun _=>b)) powD) :
      feval E (push (A.succ k) (fun _=>b)) powD := by
    obtain ⟨a,c,h0,hs⟩:=(powD_eval A P b k).mp hk
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k (A.mul b (beta E a c k))
    apply (powD_eval A P b _).mpr
    refine ⟨r,s,(hprev _ (zero_le A C0 _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with hlt|rfl
    · rw [hprev _ ((succ_le_lt A C0 _ _).mpr hlt),hprev _ (lt_le A _ _ hlt)]
      exact hs _ hlt
    · change beta E r s (A.succ i)=A.mul b (beta E a c i) at hnew
      rw [hnew,hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
  exact (powD_eval A P b d).mp (I powD (fun _=>b) hb hs d)

theorem actual_pow_unique (b d a c r s:A.α) (h:PowSeq A P b d a c) (h':PowSeq A P b d r s) :
    beta E a c d=beta E r s d :=
  histories_unique E H I d a c r s (fun _ x=>A.mul b x)
    (h.1.trans h'.1.symm) h.2 h'.2 d (ATG.PAResearch.L2525.le_refl A C0 _)

-- Canonical internal exponentiation graph (unique output).
def PowGraph (b d y:A.α) : Prop := ∃a c,PowSeq A P b d a c ∧ beta E a c d=y

theorem pow_graph_total_unique (b d:A.α) : ∃y,PowGraph A P b d y ∧
    ∀ y',PowGraph A P b d y'→y'=y := by
  obtain ⟨a,c,h⟩:=actual_pow_total A P b d
  refine ⟨beta E a c d,⟨a,c,h,rfl⟩,?_⟩
  rintro y ⟨r,s,h',hy⟩
  rw [←hy]
  exact actual_pow_unique A P b d r s a c h' h

#print axioms powD_eval
#print axioms actual_pow_total
#print axioms pow_graph_total_unique
end ATG.PAResearch.L2541

-- EXACT DECLARATIONS FROM C2545_C2552/L2549/HalfShift2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517

def args3 (a b c:PATerm) : TS
  | 0=>a
  | 1=>b
  | 2=>c
  | _=>.zero


end ATG.PAResearch.L2549

-- EXACT DECLARATIONS FROM C2529_C2536/L2533/NativeCollection2533.lean
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
theorem expanded_teval (ρ:A.Env) (t:PATerm) :
    Arithmetic.teval E ρ t=Arithmetic.teval A ρ t := by
  induction t <;> simp_all [Arithmetic.teval,expanded]


end ATG.PAResearch.L2533

-- EXACT DECLARATIONS FROM C2545_C2552/L2549/AlternativeD2549.lean
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
def powGraphD : DFormula :=
  .ex (.ex (dand (dand (dbeta (.var 1) (.var 0) .zero (.succ .zero))
    (dallBelow (.var 2) (.ex (.ex
      (dand (dand (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
                  (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0)))
            (.eq (.var 0) (.mul (.var 6) (.var 1))))))))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 4))))

def powAt (b d y:PATerm) : DFormula := substF (args3 d b y) powGraphD

theorem powGraphD_eval (ρ:A.Env) :
    feval E ρ powGraphD ↔ PowGraph A P (ρ 1) (ρ 0) (ρ 2) := by
  unfold powGraphD PowGraph PowSeq
  change (∃a c,feval E (Arithmetic.push c (Arithmetic.push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨a,c,⟨h0,h⟩,he⟩
    refine ⟨a,c,⟨h0.symm,?_⟩,he.symm⟩
    intro i hi
    obtain ⟨u,v,hv⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hv
    have hu : u=beta E a c i := hv.1.1
    have hv':v=beta E a c (A.succ i):=hv.1.2
    have hh:v=A.mul (ρ 1) u:=hv.2
    rw [←hv',hh,hu]
  · rintro ⟨a,c,⟨h0,h⟩,he⟩
    refine ⟨a,c,⟨h0.symm,?_⟩,he.symm⟩
    intro i hi
    refine ⟨beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨⟨rfl,rfl⟩,h i hi⟩

theorem powAt_eval (ρ:A.Env) (b d y:PATerm) :
    feval A ρ (powAt b d y) ↔ PowGraph A P
      (Arithmetic.teval A ρ b) (Arithmetic.teval A ρ d) (Arithmetic.teval A ρ y) := by
  rw [←feval_expanded A C0,powAt,Arithmetic.substF_eval,powGraphD_eval A P]
  simp only [Arithmetic.envT,args3,expanded_teval A P]


end ATG.PAResearch.L2549

-- EXACT DECLARATIONS FROM C2617_C2624/L2621/SigmaBase2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval teval push beta)
set_option maxHeartbeats 1800000

-- A literal bounded arithmetic formula certificate, also closed under
-- capture-avoiding substitution of pure arithmetic terms. This grammar
-- has no unbounded quantifiers or arbitrary formula-truth atom.
inductive Bounded : DFormula→Type
  | eq (s t:PATerm):Bounded (.eq s t)
  | lt (s t:PATerm):Bounded (dlt s t)
  | le (s t:PATerm):Bounded (dle s t)
  | neg {p}:Bounded p→Bounded (.neg p)
  | imp {p q}:Bounded p→Bounded q→Bounded (.imp p q)
  | and {p q}:Bounded p→Bounded q→Bounded (dand p q)
  | or {p q}:Bounded p→Bounded q→Bounded (dor p q)
  | all (t:PATerm) {p}:Bounded p→Bounded (dallBelow t p)
  | ex (t:PATerm) {p}:Bounded p→Bounded (dexBelow t p)
  | subst (s:TS) {p}:Bounded p→Bounded (substF s p)

-- A real pure-arithmetic Sigma1 witness: one existential numeric witness,
-- followed by a bounded matrix; equivalence in every genuine PA model.
structure Sigma (f:DFormula) where
  matrix : DFormula
  bounded : Bounded matrix
  exact : ∀(A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env),
    feval A ρ f↔∃w:A.α,feval A (push w ρ) matrix

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

include P in
theorem pure_dex (ρ:A.Env) (t:PATerm) (f:DFormula):
    feval A ρ (dexBelow t f)↔∃x,ltP A x (teval A ρ t)∧feval A (push x ρ) f := by
  rw [←feval_expanded A C0,Arithmetic.dexBelow_eval E H,teval_expanded A C0]
  constructor
  · rintro ⟨x,hx,he⟩;exact ⟨x,hx,(feval_expanded A C0 _ _).mp he⟩
  · rintro ⟨x,hx,he⟩;exact ⟨x,hx,(feval_expanded A C0 _ _).mpr he⟩

include P in
theorem pure_dall (ρ:A.Env) (t:PATerm) (f:DFormula):
    feval A ρ (dallBelow t f)↔∀x,ltP A x (teval A ρ t)→feval A (push x ρ) f := by
  rw [←feval_expanded A C0,Arithmetic.dallBelow_eval E H,teval_expanded A C0]
  constructor
  · intro h x hx;exact (feval_expanded A C0 _ _).mp (h x hx)
  · intro h x hx;exact (feval_expanded A C0 _ _).mpr (h x hx)

def shiftMap : TS := fun i=>.var (i+1)
def skip1 : TS
  | 0=>.var 0
  | i+1=>.var (i+2)
def skip2 : TS
  | 0=>.var 0
  | 1=>.var 1
  | i+2=>.var (i+3)

def boundedWitness (p:DFormula):DFormula :=
  dexBelow (.succ (.var 0)) (substF skip1 p)

include P in
theorem boundedWitness_eval (p:DFormula) (ρ:A.Env) (B:A.α):
    feval A (push B ρ) (boundedWitness p)↔∃w,leP A w B∧feval A (push w ρ) p := by
  unfold boundedWitness
  rw [pure_dex A P]
  have he(w:A.α):Arithmetic.envT A (push w (push B ρ)) skip1=push w ρ:=by
    funext i;cases i <;> rfl
  constructor
  · rintro ⟨w,hw,hp⟩
    rw [Arithmetic.substF_eval,he] at hp
    exact ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mp hw,hp⟩
  · rintro ⟨w,hw,hp⟩
    refine ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mpr hw,?_⟩
    rw [Arithmetic.substF_eval,he]
    exact hp

def sigma_of_bounded {p:DFormula} (h:Bounded p):Sigma p where
  matrix:=substF shiftMap p
  bounded:=.subst _ h
  exact:=by
    intro A P ρ
    have he(w:A.α):Arithmetic.envT A (push w ρ) shiftMap=ρ:=rfl
    constructor
    · intro h
      refine ⟨A.zero,?_⟩
      rw [Arithmetic.substF_eval,he];exact h
    · rintro ⟨w,h⟩
      rw [Arithmetic.substF_eval,he] at h
      exact h

def sigma_and {p q:DFormula} (a:Sigma p) (b:Sigma q):Sigma (dand p q) where
  matrix:=dand (boundedWitness a.matrix) (boundedWitness b.matrix)
  bounded:=.and (.ex _ (.subst _ a.bounded)) (.ex _ (.subst _ b.bounded))
  exact:=by
    intro A P ρ
    rw [Arithmetic.dand_eval,a.exact A P,b.exact A P]
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      refine ⟨A.add u v,?_⟩
      rw [Arithmetic.dand_eval,boundedWitness_eval A P,boundedWitness_eval A P]
      exact ⟨⟨u,add_ge_left A _ _,hu⟩,⟨v,add_ge_right A (core_of_literal_PA A P) _ _,hv⟩⟩
    · rintro ⟨B,h⟩
      rw [Arithmetic.dand_eval,boundedWitness_eval A P,boundedWitness_eval A P] at h
      rcases h with ⟨⟨u,_,hu⟩,⟨v,_,hv⟩⟩
      exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩

def sigma_or {p q:DFormula} (a:Sigma p) (b:Sigma q):Sigma (dor p q) where
  matrix:=dor (boundedWitness a.matrix) (boundedWitness b.matrix)
  bounded:=.or (.ex _ (.subst _ a.bounded)) (.ex _ (.subst _ b.bounded))
  exact:=by
    intro A P ρ
    rw [Arithmetic.dor_eval,a.exact A P,b.exact A P]
    constructor
    · rintro (⟨u,hu⟩|⟨v,hv⟩)
      · refine ⟨u,?_⟩
        rw [Arithmetic.dor_eval,boundedWitness_eval A P,boundedWitness_eval A P]
        exact Or.inl ⟨u,le_refl A (core_of_literal_PA A P) _,hu⟩
      · refine ⟨v,?_⟩
        rw [Arithmetic.dor_eval,boundedWitness_eval A P,boundedWitness_eval A P]
        exact Or.inr ⟨v,le_refl A (core_of_literal_PA A P) _,hv⟩
    · rintro ⟨B,h⟩
      rw [Arithmetic.dor_eval,boundedWitness_eval A P,boundedWitness_eval A P] at h
      rcases h with ⟨u,_,hu⟩|⟨v,_,hv⟩
      · exact Or.inl ⟨u,hu⟩
      · exact Or.inr ⟨v,hv⟩

-- Context under a bounded body variable x and the outer certificate B.
def childBound (p:DFormula):DFormula :=
  dexBelow (.succ (.var 1)) (substF skip2 p)

include P in
theorem childBound_eval (p:DFormula) (ρ:A.Env) (B x:A.α):
    feval A (push x (push B ρ)) (childBound p)↔
      ∃w,leP A w B∧feval A (push w (push x ρ)) p:=by
  unfold childBound
  rw [pure_dex A P]
  have he(w:A.α):Arithmetic.envT A (push w (push x (push B ρ))) skip2=push w (push x ρ):=by
    funext i;rcases i with _|_|i <;> rfl
  constructor
  · rintro ⟨w,hw,hp⟩
    rw [Arithmetic.substF_eval,he] at hp
    exact ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mp hw,hp⟩
  · rintro ⟨w,hw,hp⟩
    refine ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mpr hw,?_⟩
    rw [Arithmetic.substF_eval,he];exact hp

def sigma_ex {f:DFormula} (h:Sigma f):Sigma (.ex f) where
  matrix:=dexBelow (.succ (.var 0)) (childBound h.matrix)
  bounded:=.ex _ (.ex _ (.subst _ h.bounded))
  exact:=by
    intro A P ρ
    change (∃x:A.α,feval A (push x ρ) f)↔_
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨w,hw⟩:=(h.exact A P _).mp hx
      refine ⟨A.add x w,?_⟩
      rw [pure_dex A P]
      refine ⟨x,(lt_succ_le A (core_of_literal_PA A P) _ _).mpr (add_ge_left A _ _),?_⟩
      exact (childBound_eval A P _ _ _ _).mpr ⟨w,add_ge_right A (core_of_literal_PA A P) _ _,hw⟩
    · rintro ⟨B,hB⟩
      rw [pure_dex A P] at hB
      obtain ⟨x,_,hx⟩:=hB
      obtain ⟨w,_,hw⟩:=(childBound_eval A P _ _ _ _).mp hx
      exact ⟨x,(h.exact A P _).mpr ⟨w,hw⟩⟩

def sigma_dex (t:PATerm) {f:DFormula} (h:Sigma f):Sigma (dexBelow t f) where
  matrix:=dexBelow (liftT t) (childBound h.matrix)
  bounded:=.ex _ (.ex _ (.subst _ h.bounded))
  exact:=by
    intro A P ρ
    rw [pure_dex A P]
    constructor
    · rintro ⟨x,hx,hf⟩
      obtain ⟨w,hw⟩:=(h.exact A P _).mp hf
      refine ⟨w,?_⟩
      rw [pure_dex A P,Arithmetic.liftT_eval]
      exact ⟨x,hx,(childBound_eval A P _ _ _ _).mpr ⟨w,le_refl A (core_of_literal_PA A P) _,hw⟩⟩
    · rintro ⟨B,hB⟩
      rw [pure_dex A P,Arithmetic.liftT_eval] at hB
      obtain ⟨x,hx,hf⟩:=hB
      obtain ⟨w,_,hw⟩:=(childBound_eval A P _ _ _ _).mp hf
      exact ⟨x,hx,(h.exact A P _).mpr ⟨w,hw⟩⟩

-- Critical closure under a possibly nonstandard bounded universal:
-- PA collection yields a common bound on all existential certificates.
def sigma_dall (t:PATerm) {f:DFormula} (h:Sigma f):Sigma (dallBelow t f) where
  matrix:=dallBelow (liftT t) (childBound h.matrix)
  bounded:=.all _ (.ex _ (.subst _ h.bounded))
  exact:=by
    intro A P ρ
    rw [pure_dall A P]
    constructor
    · intro hall
      have ht:∀x,ltP A x (teval A ρ t)→∃w,feval A (push w (push x ρ)) h.matrix:=
        fun x hx=>(h.exact A P _).mp (hall x hx)
      obtain ⟨a,b,hc⟩:=actual_PA_collect A P h.matrix ρ (teval A ρ t) ht
      refine ⟨a,?_⟩
      rw [pure_dall A P,Arithmetic.liftT_eval]
      intro x hx
      exact (childBound_eval A P _ _ _ _).mpr ⟨beta (expanded A (core_of_literal_PA A P)) a b x,beta_residue_bounded A (core_of_literal_PA A P) _ _ _,hc x hx⟩
    · rintro ⟨B,hB⟩
      rw [pure_dall A P,Arithmetic.liftT_eval] at hB
      intro x hx
      obtain ⟨w,_,hw⟩:=(childBound_eval A P _ _ _ _).mp (hB x hx)
      exact (h.exact A P _).mpr ⟨w,hw⟩

def sigmaSubstMap (s:TS):TS
  | 0=>.var 0
  | i+1=>liftT (s i)

def sigma_subst (s:TS) {f:DFormula} (h:Sigma f):Sigma (substF s f) where
  matrix:=substF (sigmaSubstMap s) h.matrix
  bounded:=.subst _ h.bounded
  exact:=by
    intro A P ρ
    rw [Arithmetic.substF_eval,h.exact A P]
    have he(w:A.α):Arithmetic.envT A (push w ρ) (sigmaSubstMap s)=
        push w (Arithmetic.envT A ρ s):=by
      funext i;cases i
      · rfl
      · exact Arithmetic.liftT_eval A w ρ (s _)
    constructor
    · rintro ⟨w,hw⟩;refine ⟨w,?_⟩;rw [Arithmetic.substF_eval,he];exact hw
    · rintro ⟨w,hw⟩;rw [Arithmetic.substF_eval,he] at hw;exact ⟨w,hw⟩

#print axioms pure_dex
#print axioms pure_dall
#print axioms sigma_of_bounded
#print axioms sigma_and
#print axioms sigma_or
#print axioms sigma_ex
#print axioms sigma_dex
#print axioms sigma_dall
#print axioms sigma_subst
end ATG.PAResearch.L2621

-- EXACT DECLARATIONS FROM C2617_C2624/L2621/SigmaPrimitive2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517

def sbEq (x y:PATerm):Sigma (.eq x y):=sigma_of_bounded (.eq x y)
def sbLe (x y:PATerm):Sigma (dle x y):=sigma_of_bounded (.le x y)
def sbLt (x y:PATerm):Sigma (dlt x y):=sigma_of_bounded (.lt x y)

def sigma_rem (a b r:PATerm):Sigma (drem a b r):=
  sigma_and (sigma_ex (sbEq _ _)) (sbLt r b)

def sigma_beta (a b i x:PATerm):Sigma (dbeta a b i x):=sigma_rem _ _ _


end ATG.PAResearch.L2621

-- EXACT DECLARATIONS FROM C2617_C2624/L2621/SigmaPrimitive2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2549

def sigma_powGraph : Sigma powGraphD :=
  sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_beta _ _ _ _) (sigma_dall _ (sigma_ex (sigma_ex
      (sigma_and (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _)) (sbEq _ _))))))
    (sigma_beta _ _ _ _)))

def sigma_powAt (b d y:PATerm):Sigma (powAt b d y):=sigma_subst _ sigma_powGraph


end ATG.PAResearch.L2621

-- EXACT DECLARATIONS FROM C2633_C2640/L2637/DenseBoundCore2637.lean
namespace ATG.PAResearch.L2637Core
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open Arithmetic (feval push teval)
set_option maxHeartbeats 1000000

-- Independent literal finite numeral and canonical 2-argument graph context.
def numeral : Nat→PATerm
  | 0=>.zero
  | n+1=>.succ (numeral n)
def graphEnv (A:Arithmetic) (B K:A.α):A.Env:=push B (fun _=>K)

theorem numeral_const (A:Arithmetic) (ρ η:A.Env) (n:Nat):
    teval A ρ (numeral n)=teval A η (numeral n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg A.succ ih

def denseGraph (a b:Nat):DFormula :=
  .ex (dand (powAt (numeral 2) (.add (.mul (numeral a) (.var 2)) (numeral b)) (.var 0))
            (powAt (numeral 2) (.succ (.var 0)) (.var 1)))

def denseGraphSigma (a b:Nat):ATG.PAResearch.L2621.Sigma (denseGraph a b):=
  sigma_ex (sigma_and (sigma_powAt _ _ _) (sigma_powAt _ _ _))

theorem denseGraph_eval (A:Arithmetic.{0}) (P:ModelsPA A) (a b:Nat) (B K:A.α):
    feval A (graphEnv A B K) (denseGraph a b) ↔
      ∃n,PowGraph A P (teval A (fun _=>A.zero) (numeral 2))
          (A.add (A.mul (teval A (fun _=>A.zero) (numeral a)) K)
                        (teval A (fun _=>A.zero) (numeral b))) n ∧
         PowGraph A P (teval A (fun _=>A.zero) (numeral 2)) (A.succ n) B:=by
  unfold denseGraph
  change (∃n,feval A (push n (graphEnv A B K)) (dand _ _))↔_
  apply exists_congr
  intro n
  rw [Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P]
  change (PowGraph A P (teval A (push n (graphEnv A B K)) (numeral 2))
      (A.add (A.mul (teval A (push n (graphEnv A B K)) (numeral a)) K)
                      (teval A (push n (graphEnv A B K)) (numeral b))) n ∧
     PowGraph A P (teval A (push n (graphEnv A B K)) (numeral 2)) (A.succ n) B) ↔ _
  rw [numeral_const A (push n (graphEnv A B K)) (fun _=>A.zero) 2,
      numeral_const A (push n (graphEnv A B K)) (fun _=>A.zero) a,
      numeral_const A (push n (graphEnv A B K)) (fun _=>A.zero) b]

theorem denseGraph_total (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A) (K:A.α):
    ∃B,feval A (graphEnv A B K) (denseGraph a b) ∧
      ∀B',feval A (graphEnv A B' K) (denseGraph a b)→B'=B:=by
  let two:=teval A (fun _=>A.zero) (numeral 2)
  let exp:=A.add (A.mul (teval A (fun _=>A.zero) (numeral a)) K) (teval A (fun _=>A.zero) (numeral b))
  obtain ⟨n,hn,hnU⟩:=pow_graph_total_unique A P two exp
  obtain ⟨B,hB,hBU⟩:=pow_graph_total_unique A P two (A.succ n)
  refine ⟨B,(denseGraph_eval A P a b B K).mpr ⟨n,hn,hB⟩,?_⟩
  intro B' h
  obtain ⟨n',hn',hB'⟩:=(denseGraph_eval A P a b B' K).mp h
  have he:n'=n:=hnU n' hn'
  subst n'
  exact hBU B' hB'

#print axioms denseGraphSigma
#print axioms denseGraph_eval
#print axioms denseGraph_total
end ATG.PAResearch.L2637Core

#print axioms ATG.PAResearch.L2525.expanded_beta
#print axioms ATG.PAResearch.L2549.powAt_eval
#print axioms ATG.PAResearch.L2621.sigma_powAt
#print axioms ATG.PAResearch.L2637Core.denseGraphSigma
#print axioms ATG.PAResearch.L2637Core.denseGraph_eval
#print axioms ATG.PAResearch.L2637Core.denseGraph_total
