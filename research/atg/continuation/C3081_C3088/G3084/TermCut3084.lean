import BinaryPVProof
namespace G3084
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof

/-- An actual historical formed PV term factored as literal simultaneous
    substitution is determined by the supplied subterm values. This
    requires no bound on the computation of the enclosing function. -/
theorem term_cut_actual (M:Structure) {n m:Nat} (s:Sub n m)
    (t:Term n)(u v:Env M m)
    (cutEq:∀ j,value M (s j) u=value M (s j) v):
    value M (substTerm s t) u=value M (substTerm s t) v := by
  have h : envSub M u s=envSub M v s:=funext cutEq
  rw [value_subst,value_subst,h]

/-- The analogous literal formula context, even with quantification;
    no claim arbitrary proof terms admit small such contexts. -/
theorem formula_cut_actual (M:Structure) {n m:Nat}(s:Sub n m)
    (p:Form n)(u v:Env M m)
    (cutEq:∀ j,value M (s j) u=value M (s j) v):
    Holds M u (subst s p) ↔ Holds M v (subst s p) := by
  have h : envSub M u s=envSub M v s:=funext cutEq
  rw [holds_subst,holds_subst,h]

#print axioms term_cut_actual
#print axioms formula_cut_actual
end G3084
