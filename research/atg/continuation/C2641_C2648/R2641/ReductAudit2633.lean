import FeasibleLowerBounds.JerabekReduct
import FeasibleLowerBounds.RefuterProof

open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open Cslib.Logic Cslib.Logic.BoundedArithmetic

namespace ATG.OliveiraAudit2633
/-- Full source VPVModel in every model of actual PV₁, by proved subset
    and compiler reduct, without a separately assumed source model. -/
noncomputable def sourceModel (A : Type) [L.Structure A] [A ⊨ PV₁] :
    VPVModel.{0} := by
  letI : A ⊨ Fragment := (inferInstance : A ⊨ PV₁).mono fragment_subset
  exact (reduct A).internal

/-- Exact graph selector correctness in every genuine PV₁ model. This
    precedes the final sentence/compiler theorem, but eliminates the abstract
    VPVModel premise through the actual checked reduct. -/
theorem pv_model_binary_error (ℓ : Nat) :
    ∃ N : Nat, ∀ (A : Type) [L.Structure A] [A ⊨ PV₁],
      let M := sourceModel A
      ∀ (w : M.Num) (J : Board M),
        M.le (Small.num M N) w → J.valid w →
        M.le J.D.H (Descent.pow M w ℓ) →
        J.error w (max 2 ℓ+1)
          ((Inputs.graph (max 2 ℓ)).eval M.toLFPInterp (Inputs.supply M w J)) := by
  obtain ⟨N,h⟩ := Inputs.fixed_error.{0} ℓ
  refine ⟨N,?_⟩
  intro A _ _
  dsimp only
  intro w J hw hv hs
  exact h (sourceModel A) w J hw hv hs

#print axioms reduct
#print axioms Presentation.internal
#print axioms Word.Erase.model
#print axioms loop_bound
#print axioms loop_even
#print axioms loop_odd
#print axioms sourceModel
#print axioms pv_model_binary_error
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``reduct, ``Presentation.internal, ``Word.Erase.model,
                ``loop_bound, ``loop_even, ``loop_odd, ``sourceModel, ``pv_model_binary_error] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
end ATG.OliveiraAudit2633
