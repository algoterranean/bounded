import PairPA2701
import PRGraphRec2693
namespace ATG.PAResearch.L2701
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2693
open Arithmetic (feval teval push)
set_option maxHeartbeats 2500000

-- Exact functional interpretation of the same literal standard graph
-- in every genuine PA carrier and every (possibly nonstandard) environment.
def ModelTotal {f:Nat→Nat} (F:StandardGraph f):Prop:=
  ∀(A:Arithmetic.{0})(P:ModelsPA A),∃ h:A.α→A.α,
    ∀ρ:A.Env,feval A ρ F.form↔ρ 1=h (ρ 0)

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

noncomputable def pairVal (A:Arithmetic) (a b:A.α):A.α:=by
  classical
  exact
  if ltP A a b then A.add (sq A b) a else A.add (A.add (sq A a) a) b
theorem pairRel_value (a b n:A.α):PairRel A a b n↔n=pairVal A a b:=by
  classical
  unfold PairRel pairVal
  split <;> simp [*]

noncomputable def unpairVal (A:Arithmetic.{0}) (P:ModelsPA A) (n:A.α):A.α×A.α:=
  let a:=Classical.choose (unpair_exists A P n)
  let b:=Classical.choose (Classical.choose_spec (unpair_exists A P n))
  (a,b)

include P in
theorem unpairVal_valid (n:A.α):PairRel A (unpairVal A P n).1 (unpairVal A P n).2 n:=
  Classical.choose_spec (Classical.choose_spec (unpair_exists A P n))

include P in
theorem pair_unpairVal (n:A.α):pairVal A (unpairVal A P n).1 (unpairVal A P n).2=n:=
  ((pairRel_value A _ _ _).mp (unpairVal_valid A P n)).symm

include P in
theorem unpair_pairVal (a b:A.α):unpairVal A P (pairVal A a b)=(a,b):=by
  have hh:=unpairVal_valid A P (pairVal A a b)
  have hp:PairRel A a b (pairVal A a b):=(pairRel_value A _ _ _).mpr rfl
  obtain ⟨h1,h2⟩:=unpair_unique A P hh hp
  exact Prod.ext h1 h2

theorem pairAt_model_value (ρ:A.Env) (a b n:PATerm):
    feval A ρ (pairAt a b n)↔teval A ρ n=pairVal A (teval A ρ a) (teval A ρ b):=by
  rw [pairAt_model,pairRel_value]

theorem graphAt_model {f:Nat→Nat} {F:StandardGraph f} {h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ F.form↔ρ 1=h (ρ 0)) (x y:PATerm) (ρ:A.Env):
    feval A ρ (graphAt F x y)↔teval A ρ y=h (teval A ρ x):=by
  rw [graphAt,Arithmetic.substF_eval,H]
  rfl

theorem zeroGraph_total:ModelTotal zeroGraph:=by
  intro A P
  exact ⟨fun _=>A.zero,fun _=>Iff.rfl⟩
theorem succGraph_total:ModelTotal succGraph:=by
  intro A P
  exact ⟨A.succ,fun _=>Iff.rfl⟩
theorem leftGraph_total:ModelTotal leftGraph:=by
  intro A P
  refine ⟨fun n=>(unpairVal A P n).1,?_⟩
  intro ρ
  change (∃ b,feval A (push b ρ) (pairAt (.var 2) (.var 0) (.var 1)))↔_
  simp only [pairAt_model_value]
  change (∃b,ρ 0=pairVal A (ρ 1) b)↔_
  constructor
  · rintro ⟨b,hb⟩;rw [hb,unpair_pairVal]
  · intro h;exact ⟨(unpairVal A P (ρ 0)).2,by rw [h,pair_unpairVal]⟩
theorem rightGraph_total:ModelTotal rightGraph:=by
  intro A P
  refine ⟨fun n=>(unpairVal A P n).2,?_⟩
  intro ρ
  change (∃ a,feval A (push a ρ) (pairAt (.var 0) (.var 2) (.var 1)))↔_
  simp only [pairAt_model_value]
  change (∃a,ρ 0=pairVal A a (ρ 1))↔_
  constructor
  · rintro ⟨a,ha⟩;rw [ha,unpair_pairVal]
  · intro h;exact ⟨(unpairVal A P (ρ 0)).1,by rw [h,pair_unpairVal]⟩

theorem compGraph_total {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g}
    (hf:ModelTotal F) (hg:ModelTotal G):ModelTotal (compGraph F G):=by
  intro A P
  obtain ⟨f',hf'⟩:=hf A P
  obtain ⟨g',hg'⟩:=hg A P
  refine ⟨fun n=>f' (g' n),?_⟩
  intro ρ
  change (∃ z,feval A (push z ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,graphAt_model A hg',graphAt_model A hf']
  change (∃z,z=g' (ρ 0)∧ρ 1=f' z)↔_
  constructor
  · rintro ⟨z,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

theorem pairGraph_total {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g}
    (hf:ModelTotal F) (hg:ModelTotal G):ModelTotal (pairGraph F G):=by
  intro A P
  obtain ⟨f',hf'⟩:=hf A P
  obtain ⟨g',hg'⟩:=hg A P
  refine ⟨fun n=>pairVal A (f' n) (g' n),?_⟩
  intro ρ
  change (∃a b,feval A (push b (push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,graphAt_model A hf',graphAt_model A hg',pairAt_model_value]
  change (∃a b,a=f' (ρ 0)∧b=g' (ρ 0)∧ρ 1=pairVal A a b)↔_
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩;exact h
  · intro h;exact ⟨_,_,rfl,rfl,h⟩

#print axioms pair_unpairVal
#print axioms unpair_pairVal
#print axioms graphAt_model
#print axioms leftGraph_total
#print axioms rightGraph_total
#print axioms compGraph_total
#print axioms pairGraph_total
end ATG.PAResearch.L2701
