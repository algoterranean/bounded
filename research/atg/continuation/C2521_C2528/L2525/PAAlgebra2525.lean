import ModelPA2517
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
