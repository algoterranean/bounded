import ArithmeticUltra2613
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1800000
variable {ι:Type} (U:Ultrafilter ι) (A:ι→Arithmetic.{0})
local notation "M" => ultraArithmetic U A

theorem lift_env (ρ:Arithmetic.Env M):
    ∃r:Nat→∀i,(A i).α,ρ=mkEnv U A r := by
  classical
  have h (j:Nat):∃x:∀i,(A i).α,mk U A x=ρ j := Quotient.exists_rep (ρ j)
  refine ⟨fun j=>Classical.choose (h j),?_⟩
  funext j
  exact (Classical.choose_spec (h j)).symm

theorem step_los (f:DFormula) (r:Nat→∀i,(A i).α)
    (hs:∀x:(M).α,feval M (push x (mkEnv U A r)) f→feval M (push ((M).succ x) (mkEnv U A r)) f):
    ∀ᶠ i in U,∀x:(A i).α,feval (A i) (push x (coordEnv A r i)) f→
      feval (A i) (push ((A i).succ x) (coordEnv A r i)) f := by
  classical
  by_contra hn
  have hbad:∀ᶠ i in U,¬∀x:(A i).α,feval (A i) (push x (coordEnv A r i)) f→
      feval (A i) (push ((A i).succ x) (coordEnv A r i)) f := Ultrafilter.eventually_not.mpr hn
  let Good (i:ι) (x:(A i).α):Prop:=feval (A i) (push x (coordEnv A r i)) f
  let Bad (i:ι) (x:(A i).α):Prop:=Good i x∧¬Good i ((A i).succ x)
  let x:∀i,(A i).α:=fun i=>if hi:∃y,Bad i y then Classical.choose hi else (A i).zero
  have hx:∀ᶠ i in U,Bad i (x i) := hbad.mono (fun i hi=>by
    have he:∃y,Bad i y:=by
      obtain ⟨y,hy⟩:=Classical.not_forall.mp hi
      exact ⟨y,Classical.not_imp.mp hy⟩
    dsimp [x];rw [dif_pos he];exact Classical.choose_spec he)
  have transfer (y:∀i,(A i).α):feval M (push (mk U A y) (mkEnv U A r)) f↔
      ∀ᶠ i in U,Good i (y i) := by
    unfold Good
    rw [push_mk,formula_los]
    simp only [push_coord]
  have hprev:feval M (push (mk U A x) (mkEnv U A r)) f :=
    (transfer x).mpr (hx.mono (fun i h=>h.1))
  have hnxt:=hs (mk U A x) hprev
  have htrue:∀ᶠ i in U,Good i ((A i).succ (x i)):=(transfer (fun i=>(A i).succ (x i))).mp hnxt
  have hfalse:∀ᶠ i in U,¬Good i ((A i).succ (x i)):=hx.mono (fun i h=>h.2)
  exact (Ultrafilter.eventually_not.mp hfalse) htrue

theorem ultra_PA (hPA:∀i,ModelsPA (A i)):ModelsPA M := by
  constructor
  · intro f hf ρ
    obtain ⟨r,rfl⟩:=lift_env U A ρ
    apply (formula_los U A _ _).mpr
    exact Filter.Eventually.of_forall (fun i=>(hPA i).1 f hf _)
  · intro f ρ hb hs x
    obtain ⟨r,rfl⟩:=lift_env U A ρ
    have hbase:∀ᶠ i in U,feval (A i) (push (A i).zero (coordEnv A r i)) f := by
      have hb':feval M (mkEnv U A (pushProd A (fun i=>(A i).zero) r)) f:=by
        rw [←push_mk];exact hb
      have h:=(formula_los U A _ _).mp hb'
      simpa only [←push_coord] using h
    have hstep:=step_los U A f r hs
    obtain ⟨y,rfl⟩:=Quotient.exists_rep x
    change feval M (push (mk U A y) (mkEnv U A r)) f
    rw [push_mk]
    apply (formula_los U A _ _).mpr
    exact (hbase.and hstep).mono (fun i hi=>by
      rw [←push_coord]
      exact (hPA i).2 f (coordEnv A r i) hi.1 hi.2 (y i))

#print axioms lift_env
#print axioms step_los
#print axioms ultra_PA
end ATG.PAResearch.L2613
