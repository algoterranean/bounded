import SigmaDual2621
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval push)
set_option maxHeartbeats 1200000

structure Delta (f:DFormula) where
  yes : Sigma f
  no : Sigma (.neg f)

def delta_bounded {f:DFormula} (h:Bounded f):Delta f :=
  ⟨sigma_of_bounded h,sigma_of_bounded (.neg h)⟩

def delta_equiv {p q:DFormula} (h:Delta p)
    (he:∀(A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env),feval A ρ q↔feval A ρ p):Delta q:=
  ⟨sigma_equiv h.yes he,sigma_equiv h.no (fun A P ρ=>not_congr (he A P ρ))⟩

def delta_neg {f:DFormula} (h:Delta f):Delta (.neg f) :=
  ⟨h.no,sigma_equiv h.yes (fun A P ρ=>by
      change (¬¬feval A ρ f)↔_;exact Classical.not_not)⟩

def delta_and {p q:DFormula} (a:Delta p) (b:Delta q):Delta (dand p q):=
  ⟨sigma_and a.yes b.yes,sigma_equiv (sigma_or a.no b.no) (fun A P ρ=>by
    change (¬feval A ρ (dand p q))↔_
    rw [Arithmetic.dand_eval,Arithmetic.dor_eval]
    change (¬(feval A ρ p∧feval A ρ q))↔(¬feval A ρ p∨¬feval A ρ q)
    tauto)⟩

def delta_or {p q:DFormula} (a:Delta p) (b:Delta q):Delta (dor p q):=
  ⟨sigma_or a.yes b.yes,sigma_equiv (sigma_and a.no b.no) (fun A P ρ=>by
    change (¬feval A ρ (dor p q))↔_
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval]
    change (¬(feval A ρ p∨feval A ρ q))↔(¬feval A ρ p∧¬feval A ρ q)
    tauto)⟩

def delta_imp {p q:DFormula} (a:Delta p) (b:Delta q):Delta (.imp p q):=
  delta_equiv (delta_or (delta_neg a) b) (fun A P ρ=>by
    rw [Arithmetic.dor_eval]
    change (feval A ρ p→feval A ρ q)↔(¬feval A ρ p∨feval A ρ q)
    tauto)

def delta_subst (s:TS) {p:DFormula} (a:Delta p):Delta (substF s p):=
  ⟨sigma_subst s a.yes,sigma_subst s a.no⟩

def delta_dall (t:PATerm) {p:DFormula} (a:Delta p):Delta (dallBelow t p):=
  ⟨sigma_dall t a.yes,sigma_equiv (sigma_dex t a.no) (fun A P ρ=>by
    change (¬feval A ρ (dallBelow t p))↔_
    rw [pure_dall A P,pure_dex A P]
    change (¬∀x,ltP A x (Arithmetic.teval A ρ t)→feval A (push x ρ) p)↔
      (∃x,ltP A x (Arithmetic.teval A ρ t)∧¬feval A (push x ρ) p)
    classical
    push_neg; rfl)⟩

def delta_dex (t:PATerm) {p:DFormula} (a:Delta p):Delta (dexBelow t p):=
  ⟨sigma_dex t a.yes,sigma_equiv (sigma_dall t a.no) (fun A P ρ=>by
    change (¬feval A ρ (dexBelow t p))↔_
    rw [pure_dex A P,pure_dall A P]
    change (¬∃x,ltP A x (Arithmetic.teval A ρ t)∧feval A (push x ρ) p)↔
      (∀x,ltP A x (Arithmetic.teval A ρ t)→¬feval A (push x ρ) p)
    classical
    push_neg; rfl)⟩

#print axioms delta_and
#print axioms delta_or
#print axioms delta_dall
#print axioms delta_dex
end ATG.PAResearch.L2621
