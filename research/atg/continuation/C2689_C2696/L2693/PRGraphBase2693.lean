import StandardDense2645
import Mathlib.Data.Nat.Pairing
namespace ATG.PAResearch.L2693
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open Arithmetic (feval teval push beta)
set_option maxHeartbeats 3000000

-- A literal pure-arithmetic Sigma1 graph, exact on the standard model
-- for every environment (not just one convenient zero-tailed environment).
structure StandardGraph (f:Nat→Nat) where
  form:DFormula
  sigma:Sigma form
  exact:∀ ρ:Nat→Nat, feval StandardNat ρ form ↔ ρ 1=f (ρ 0)

def graphAt {f:Nat→Nat} (G:StandardGraph f) (x y:PATerm):DFormula:=
  substF (args2 x y) G.form
theorem graphAt_exact {f:Nat→Nat} (G:StandardGraph f) (x y:PATerm) (ρ:Nat→Nat):
    feval StandardNat ρ (graphAt G x y)↔teval StandardNat ρ y=f (teval StandardNat ρ x):=by
  rw [graphAt,Arithmetic.substF_eval,G.exact]
  rfl
def graphAt_sigma {f:Nat→Nat} (G:StandardGraph f) (x y:PATerm):Sigma (graphAt G x y):=
  sigma_subst (args2 x y) G.sigma

def pairAt (a b y:PATerm):DFormula:=
  dor (dand (dlt a b) (.eq y (.add (.mul b b) a)))
      (dand (.neg (dlt a b)) (.eq y (.add (.add (.mul a a) a) b)))

theorem std_ltP (a b:Nat):ltP StandardNat a b↔a<b:=by
  change (∃x:Nat,a+(x+1)=b)↔_
  constructor
  · rintro ⟨x,hx⟩;omega
  · intro h;exact ⟨b-a-1,by omega⟩

theorem pairAt_exact (ρ:Nat→Nat) (a b y:PATerm):
    feval StandardNat ρ (pairAt a b y) ↔
      teval StandardNat ρ y=Nat.pair (teval StandardNat ρ a) (teval StandardNat ρ b):=by
  rw [pairAt,Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,dlt_eval_pure]
  change ((ltP StandardNat _ _ ∧ _)∨((¬feval StandardNat ρ (dlt a b))∧_))↔_
  rw [dlt_eval_pure,std_ltP]
  let u:Nat:=teval StandardNat ρ a
  let v:Nat:=teval StandardNat ρ b
  let w:Nat:=teval StandardNat ρ y
  change ((u<v ∧ w=v*v+u)∨(¬u<v∧w=u*u+u+v))↔w=Nat.pair u v
  unfold Nat.pair
  split <;> simp [*]

def pairAt_sigma (a b y:PATerm):Sigma (pairAt a b y):=
  sigma_of_bounded (.or (.and (.lt _ _) (.eq _ _)) (.and (.neg (.lt _ _)) (.eq _ _)))

def zeroGraph : StandardGraph (fun _=>0) where
  form:=.eq (.var 1) .zero
  sigma:=sigma_of_bounded (.eq _ _)
  exact:=fun _=>Iff.rfl
def succGraph : StandardGraph Nat.succ where
  form:=.eq (.var 1) (.succ (.var 0))
  sigma:=sigma_of_bounded (.eq _ _)
  exact:=fun _=>Iff.rfl
def leftGraph : StandardGraph (fun n=>n.unpair.1) where
  form:=.ex (pairAt (.var 2) (.var 0) (.var 1))
  sigma:=sigma_ex (pairAt_sigma _ _ _)
  exact:=by
    intro ρ
    change (∃ b:Nat,feval StandardNat (push b ρ) (pairAt (.var 2) (.var 0) (.var 1)))↔_
    simp only [pairAt_exact]
    change (∃b,ρ 0=Nat.pair (ρ 1) b)↔_
    constructor
    · rintro ⟨b,hb⟩; rw [hb,Nat.unpair_pair]
    · intro h;exact ⟨(ρ 0).unpair.2,by rw [h,Nat.pair_unpair]⟩

def rightGraph : StandardGraph (fun n=>n.unpair.2) where
  form:=.ex (pairAt (.var 0) (.var 2) (.var 1))
  sigma:=sigma_ex (pairAt_sigma _ _ _)
  exact:=by
    intro ρ
    change (∃ a:Nat,feval StandardNat (push a ρ) (pairAt (.var 0) (.var 2) (.var 1)))↔_
    simp only [pairAt_exact]
    change (∃a,ρ 0=Nat.pair a (ρ 1))↔_
    constructor
    · rintro ⟨a,ha⟩; rw [ha,Nat.unpair_pair]
    · intro h;exact ⟨(ρ 0).unpair.1,by rw [h,Nat.pair_unpair]⟩

def compGraph {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g):
    StandardGraph (fun n=>f (g n)) where
  form:=.ex (dand (graphAt G (.var 1) (.var 0)) (graphAt F (.var 0) (.var 2)))
  sigma:=sigma_ex (sigma_and (graphAt_sigma G _ _) (graphAt_sigma F _ _))
  exact:=by
    intro ρ
    change (∃ z:Nat,feval StandardNat (push z ρ) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,graphAt_exact]
    change (∃z,z=g (ρ 0) ∧ ρ 1=f z)↔_
    constructor
    · rintro ⟨z,rfl,h⟩;exact h
    · intro h;exact ⟨_,rfl,h⟩

def pairGraph {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g):
    StandardGraph (fun n=>Nat.pair (f n) (g n)) where
  form:=.ex (.ex (dand (graphAt F (.var 2) (.var 1))
    (dand (graphAt G (.var 2) (.var 0)) (pairAt (.var 1) (.var 0) (.var 3)))))
  sigma:=sigma_ex (sigma_ex (sigma_and (graphAt_sigma F _ _)
    (sigma_and (graphAt_sigma G _ _) (pairAt_sigma _ _ _))))
  exact:=by
    intro ρ
    change (∃ a b:Nat,feval StandardNat (push b (push a ρ)) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,graphAt_exact,pairAt_exact]
    change (∃a b,a=f (ρ 0) ∧ b=g (ρ 0) ∧ ρ 1=Nat.pair a b)↔_
    constructor
    · rintro ⟨a,b,rfl,rfl,h⟩;exact h
    · intro h;exact ⟨_,_,rfl,rfl,h⟩

#print axioms graphAt_exact
#print axioms pairAt_exact
#print axioms pairAt_sigma
#print axioms leftGraph
#print axioms rightGraph
#print axioms compGraph
#print axioms pairGraph
end ATG.PAResearch.L2693
