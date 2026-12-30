import LiteralCore2557
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def callMap {n:Nat} (y:PATerm) (x:Fin n→PATerm) : TS
  | 0=>y
  | i+1=>if h:i<n then x ⟨i,h⟩ else .zero

def call {n:Nat} (f:LiteralFn A n) (y:PATerm) (x:Fin n→PATerm) : DFormula :=
  substF (callMap y x) f.body

theorem call_eval {n:Nat} (f:LiteralFn A n) (ρ:A.Env) (y:PATerm) (x:Fin n→PATerm) :
    feval A ρ (call A f y x) ↔ Arithmetic.teval A ρ y=f.run (fun i=>Arithmetic.teval A ρ (x i)) := by
  rw [call,Arithmetic.substF_eval,f.exact]
  have he : (fun i:Fin n=>Arithmetic.envT A ρ (callMap y x) (i.val+1))=
      (fun i=>Arithmetic.teval A ρ (x i)):=by
    funext i; simp [Arithmetic.envT,callMap,i.isLt]
  rw [he]; rfl

include P in
theorem call_eval_expanded {n:Nat} (f:LiteralFn A n) (ρ:A.Env) (y:PATerm) (x:Fin n→PATerm) :
    feval E ρ (call A f y x) ↔ Arithmetic.teval E ρ y=f.run (fun i=>Arithmetic.teval E ρ (x i)) := by
  rw [feval_expanded A C0,call_eval A]
  simp only [expanded_teval A P]

-- Finite syntax composition can use a literal existential binder for each
-- argument. Here the standard finite binder list adds one witness at a time.
def bindOne (p q:DFormula) : DFormula := .ex (dand p q)

theorem bindOne_eval (ρ:A.Env) (p q:DFormula) :
    feval A ρ (bindOne p q) ↔ ∃z,feval A (push z ρ) p∧feval A (push z ρ) q := by
  unfold bindOne
  change (∃z,feval A (push z ρ) (dand p q))↔_
  simp only [Arithmetic.dand_eval]

-- Literal bounded prefix with strict inequality. f free index 0.
def allPrefix (f:DFormula) : DFormula :=
  dallBelow (.var 0) (substF (fun i=>if i=0 then .var 0 else .var (i+1)) f)

theorem allPrefix_eval (f:DFormula) (k:A.α) (ρ:A.Env) :
    feval E (push k ρ) (allPrefix f) ↔ ∀j,ltP A j k→feval E (push j ρ) f := by
  unfold allPrefix
  rw [Arithmetic.dallBelow_eval E H]
  have he (j:A.α) : Arithmetic.envT E (push j (push k ρ)) (fun i=>if i=0 then .var 0 else .var (i+1))=push j ρ := by
    funext i;cases i with
    | zero=>rfl
    | succ i=>rfl
  simp only [Arithmetic.substF_eval,he]
  rfl

-- Strong induction for arbitrary *literal* PA arithmetic predicates.
theorem strong_literal_induction (f:DFormula) (ρ:A.Env)
    (step:∀k,(∀j,ltP A j k→feval E (push j ρ) f)→feval E (push k ρ) f) :
    ∀k,feval E (push k ρ) f := by
  have hb:feval E (push A.zero ρ) (allPrefix f):=(allPrefix_eval A P f _ _).mpr
    (fun j hj=>False.elim (not_lt_zero A C0 _ hj))
  have hs (k:A.α) (hk:feval E (push k ρ) (allPrefix f)) :
      feval E (push (A.succ k) ρ) (allPrefix f) := by
    apply (allPrefix_eval A P f _ _).mpr
    intro j hj
    rcases (lt_succ_cases A C0 _ _).mp hj with h|rfl
    · exact (allPrefix_eval A P f _ _).mp hk j h
    · exact step _ ((allPrefix_eval A P f _ _).mp hk)
  intro k
  exact step _ ((allPrefix_eval A P f _ _).mp (expanded_induction A C0 (allPrefix f) ρ hb hs k))

#print axioms call_eval
#print axioms strong_literal_induction
end ATG.PAResearch.L2557
