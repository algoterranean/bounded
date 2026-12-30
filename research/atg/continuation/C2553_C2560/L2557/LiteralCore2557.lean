import NativeCollection2533
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

-- Literal arithmetic graph certified for *every* environment, not just zero-
-- filled environments. Formula output slot 0, input slots 1,...,n.
structure LiteralFn (n:Nat) where
  body : DFormula
  run : (Fin n→A.α)→A.α
  exact : ∀ρ:A.Env,feval A ρ body ↔ ρ 0=run (fun i=>ρ (i.val+1))

def argsEnv {n:Nat} (x:Fin n→A.α) (y:A.α):A.Env
  | 0=>y
  | i+1=> if h:i<n then x ⟨i,h⟩ else A.zero

theorem env_args {n:Nat} (x:Fin n→A.α) (y:A.α):
    (fun i:Fin n=>argsEnv A x y (i.val+1))=x:=by
  funext i; simp [argsEnv,i.isLt]

theorem literal_eval {n:Nat} (f:LiteralFn A n) (x:Fin n→A.α) (y:A.α) :
    feval A (argsEnv A x y) f.body ↔ y=f.run x := by
  rw [f.exact,env_args]
  rfl

def zeroFn : LiteralFn A 0 where
  body:=.eq (.var 0) .zero
  run:=fun _=>A.zero
  exact:=fun _=>Iff.rfl

def succFn : LiteralFn A 1 where
  body:=.eq (.var 0) (.succ (.var 1))
  run:=fun x=>A.succ (x 0)
  exact:=fun _=>Iff.rfl

def addFn : LiteralFn A 2 where
  body:=.eq (.var 0) (.add (.var 1) (.var 2))
  run:=fun x=>A.add (x 0) (x 1)
  exact:=fun _=>Iff.rfl

def mulFn : LiteralFn A 2 where
  body:=.eq (.var 0) (.mul (.var 1) (.var 2))
  run:=fun x=>A.mul (x 0) (x 1)
  exact:=fun _=>Iff.rfl

end ATG.PAResearch.L2557
