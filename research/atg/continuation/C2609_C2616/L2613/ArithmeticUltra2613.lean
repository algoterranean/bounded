import GuardedTruth2597
import Mathlib.ModelTheory.Ultraproducts
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2597
open Arithmetic (feval teval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1500000

variable {ι:Type} (U:Ultrafilter ι) (A:ι→Arithmetic.{0})
local notation "F" => (U : Filter ι)
def Fam (A:ι→Arithmetic.{0}) (i:ι):Type := (A i).α
abbrev Carrier := (F).Product (Fam A)
def mk (x:∀i,(A i).α):Carrier U A := Quotient.mk'' x

theorem mk_eq (x y:∀i,(A i).α):
    mk U A x=mk U A y↔∀ᶠ i in U,x i=y i  := by
  unfold mk
  exact Quotient.eq''

noncomputable def ultraArithmetic : Arithmetic.{0} where
  α:=Carrier U A
  zero:=mk U A (fun i=>(A i).zero)
  succ:=Quotient.map' (fun x i=>(A i).succ (x i))
    (fun _ _ h=>Filter.Eventually.mono h (fun i hi=>congrArg (A i).succ hi))
  add:=Quotient.map₂ (fun x y i=>(A i).add (x i) (y i))
    (fun _ _ hx _ _ hy=>Filter.Eventually.mono (hx.and hy) (fun i hi=>congrArg₂ (A i).add hi.1 hi.2))
  mul:=Quotient.map₂ (fun x y i=>(A i).mul (x i) (y i))
    (fun _ _ hx _ _ hy=>Filter.Eventually.mono (hx.and hy) (fun i hi=>congrArg₂ (A i).mul hi.1 hi.2))
  le:=fun _ _=>False
  lt:=fun _ _=>False
  rem:=fun _ _=>mk U A (fun i=>(A i).zero)

local notation "M" => ultraArithmetic U A

def mkEnv (ρ:Nat→∀i,(A i).α):Arithmetic.Env M := fun j=>mk U A (ρ j)
def coordEnv (ρ:Nat→∀i,(A i).α) (i:ι):Arithmetic.Env (A i) := fun j=>ρ j i
def pushProd (x:∀i,(A i).α) (ρ:Nat→∀i,(A i).α):Nat→∀i,(A i).α
  | 0=>x
  | n+1=>ρ n

theorem push_mk (x:∀i,(A i).α) (ρ:Nat→∀i,(A i).α):
    push (A:=M) (mk U A x) (mkEnv U A ρ)=mkEnv U A (pushProd A x ρ):=by
  funext j;cases j <;> rfl

theorem push_coord (x:∀i,(A i).α) (ρ:Nat→∀i,(A i).α) (i:ι):
    push (A:=A i) (x i) (coordEnv A ρ i)=coordEnv A (pushProd A x ρ) i := by
  funext j;cases j <;> rfl

theorem term_los (ρ:Nat→∀i,(A i).α) (t:PATerm):
    teval M (mkEnv U A ρ) t=mk U A (fun i=>teval (A i) (coordEnv A ρ i) t) := by
  induction t with
  | zero=>rfl
  | var j=>rfl
  | succ t ih=>change (M).succ (teval M _ t)=_;rw [ih];rfl
  | add t s ih jh=>change (M).add (teval M _ t) (teval M _ s)=_;rw [ih,jh];rfl
  | mul t s ih jh=>change (M).mul (teval M _ t) (teval M _ s)=_;rw [ih,jh];rfl

-- Actual literal DFormula semantic Łoś lemma, preserving all arbitrary
-- numeral parameters, not only sentences or standard carrier truth.
theorem formula_los (ρ:Nat→∀i,(A i).α) (f:DFormula):
    feval M (mkEnv U A ρ) f↔∀ᶠ i in U,feval (A i) (coordEnv A ρ i) f:=by
  induction f generalizing ρ with
  | eq t s=>
    change (teval M (mkEnv U A ρ) t=teval M (mkEnv U A ρ) s)↔(∀ᶠ i in U,teval (A i) (coordEnv A ρ i) t=teval (A i) (coordEnv A ρ i) s)
    rw [term_los U A,term_los U A,mk_eq U A]
  | neg f ih=>
    change (¬feval M (mkEnv U A ρ) f)↔∀ᶠ i in U,¬feval (A i) (coordEnv A ρ i) f
    rw [ih,Ultrafilter.eventually_not]
  | imp f g ih jh=>
    change (feval M (mkEnv U A ρ) f→feval M (mkEnv U A ρ) g)↔∀ᶠ i in U,feval (A i) (coordEnv A ρ i) f→feval (A i) (coordEnv A ρ i) g
    rw [ih,jh,Ultrafilter.eventually_imp]
  | all f ih=>
    change (∀x:Carrier U A,feval M (push x (mkEnv U A ρ)) f)↔
      ∀ᶠ i in U,∀x:(A i).α,feval (A i) (push x (coordEnv A ρ i)) f
    have h (x:∀i,(A i).α):feval M (push (mk U A x) (mkEnv U A ρ)) f↔
        ∀ᶠ i in U,feval (A i) (push (x i) (coordEnv A ρ i)) f := by
      rw [push_mk,ih]
      simp only [push_coord]
    constructor
    · intro hall
      classical
      by_contra hn
      have hbad:∀ᶠ i in U,¬∀x:(A i).α,feval (A i) (push x (coordEnv A ρ i)) f :=
        Ultrafilter.eventually_not.mpr hn
      let x:∀i,(A i).α:=fun i=>if hi:∃y,¬feval (A i) (push y (coordEnv A ρ i)) f then Classical.choose hi else (A i).zero
      have hn':∀ᶠ i in U,¬feval (A i) (push (x i) (coordEnv A ρ i)) f:=hbad.mono (fun i hi=>by
        have he:=Classical.not_forall.mp hi
        dsimp [x];rw [dif_pos he];exact Classical.choose_spec he)
      exact (Ultrafilter.eventually_not.mp hn') ((h x).mp (hall (mk U A x)))
    · intro hall x
      obtain ⟨y,rfl⟩:=Quotient.exists_rep x
      exact (h y).mpr (hall.mono fun i hi=>hi (y i))
  | ex f ih=>
    change (∃x:Carrier U A,feval M (push x (mkEnv U A ρ)) f)↔
      ∀ᶠ i in U,∃x:(A i).α,feval (A i) (push x (coordEnv A ρ i)) f
    have h (x:∀i,(A i).α):feval M (push (mk U A x) (mkEnv U A ρ)) f↔
        ∀ᶠ i in U,feval (A i) (push (x i) (coordEnv A ρ i)) f := by
      rw [push_mk,ih]
      simp only [push_coord]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩:=Quotient.exists_rep x
      exact ((h y).mp hx).mono (fun i hi=>⟨y i,hi⟩)
    · intro hex
      classical
      let x:∀i,(A i).α:=fun i=>if hi:∃y,feval (A i) (push y (coordEnv A ρ i)) f then Classical.choose hi else (A i).zero
      exact ⟨mk U A x,(h x).mpr (hex.mono fun i hi=>by dsimp [x];rw [dif_pos hi];exact Classical.choose_spec hi)⟩

#print axioms mk_eq
#print axioms term_los
#print axioms formula_los
end ATG.PAResearch.L2613
