import AlternativeD2549
import LiteralCore2557
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

noncomputable def lenFn : LiteralFn A 1 where
  body:=lenD (.var 1) (.var 0)
  run:=fun x=>(M).length (x 0)
  exact:=by
    intro ρ
    rw [←feval_expanded A C0,lenD_graph E H Q
      (actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0))]
    rfl

noncomputable def mspRun (x i:A.α):A.α:=
  Classical.choose (div_internal_total E H (expanded_beta A C0) (expanded_induction A C0) Q x i)

theorem mspRun_graph (x i y:A.α) :
    divRel E Q x i y ↔ y=mspRun A P x i := by
  have h:=Classical.choose_spec (div_internal_total E H (expanded_beta A C0) (expanded_induction A C0) Q x i)
  exact ⟨fun hy=>div_internal_unique E H (expanded_induction A C0) Q _ _ _ _ hy h,fun he=>he.symm ▸ h⟩

noncomputable def mspFn : LiteralFn A 2 where
  body:=divAt (.var 1) (.var 2) (.var 0)
  run:=fun x=>mspRun A P (x 0) (x 1)
  exact:=by
    intro ρ
    rw [←feval_expanded A C0,divAt_eval A P]
    exact mspRun_graph A P _ _ _

noncomputable def powRun (b d:A.α):A.α:=
  Classical.choose (pow_graph_total_unique A P b d)

theorem powRun_graph (b d y:A.α) : PowGraph A P b d y ↔ y=powRun A P b d := by
  have h:=Classical.choose_spec (pow_graph_total_unique A P b d)
  exact ⟨h.2 y,fun he=>he.symm ▸ h.1⟩

def smashD : DFormula :=
  .ex (.ex (dand (dand (lenD (.var 3) (.var 1)) (lenD (.var 4) (.var 0)))
    (powAt twoT (.mul (.var 1) (.var 0)) (.var 2))))

noncomputable def smashFn : LiteralFn A 2 where
  body:=smashD
  run:=fun x=>powRun A P (twoA A) (A.mul ((M).length (x 0)) ((M).length (x 1)))
  exact:=by
    intro ρ
    unfold smashD
    change (∃i j,feval A (push j (push i ρ)) (dand _ _))↔_
    constructor
    · rintro ⟨i,j,h⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,powAt_eval A P,powRun_graph A P] at h
      have hi: i=(M).length (ρ 1):=by
        have hi:=h.1.1
        rw [←feval_expanded A C0,lenD_graph E H Q
          (actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0))] at hi
        exact hi
      have hj: j=(M).length (ρ 2):=by
        have hj:=h.1.2
        rw [←feval_expanded A C0,lenD_graph E H Q
          (actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0))] at hj
        exact hj
      change ρ 0=powRun A P (twoA A) (A.mul ((M).length (ρ 1)) ((M).length (ρ 2)))
      rw [←hi,←hj]; exact h.2
    · intro h
      refine ⟨(M).length (ρ 1),(M).length (ρ 2),?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,powAt_eval A P,powRun_graph A P]
      refine ⟨⟨?_,?_⟩,h⟩ <;>
        rw [←feval_expanded A C0,lenD_graph E H Q
          (actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0))] <;> rfl

#print axioms lenFn
#print axioms mspFn
#print axioms smashFn
end ATG.PAResearch.L2557
