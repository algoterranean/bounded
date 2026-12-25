import GrammarVPVFormedPower

/-! Exact syntactic nonproof of the prior literal N_term using the
actual code-generated axiom theory, in its universal operation expansion.
The formed marked and power names agree both standardly and in the cut. -/
namespace ATG.GrammarVPVCodedLK
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVNamed
open ATG.GrammarVPVFormation ATG.GrammarVPVFormedPower ATG.GrammarVPVTheory
open ATG.GrammarVPVProofSemantics ATG.GrammarVPVLK
noncomputable section

theorem tuple1 {A : Type} (x : Fin 1→A) : x=![x 0] := by
  funext j
  have hj : j=0 := by omega
  subst j;rfl

theorem marked_cut_eq (F : CStr) :
    capply (realizeCode markedCode) ![F]=capply marked ![F] :=
  capply_extensional _ _ (fun x=>by rw [tuple1 x]; exact marked_code_correct _) _

theorem power_cut_eq (F : CStr) :
    capply (realizeCode powerCode) ![F]=capply p2 ![F] :=
  capply_extensional _ _ (fun x=>by rw [tuple1 x]; exact power_code_correct _) _

theorem coded_original_independent :
    ¬Provable CodedVPV N_term ∧ ¬Provable CodedVPV (Formula.neg N_term) := by
  constructor
  · intro d
    have h := theorem_sound Cut coded_models_cut d
    exact expanded_independent.2.2.2 ((sat_cut _ _).mp h)
  · intro d
    have h := theorem_sound Std coded_models_std d
    exact ((sat_std _ _).mp h) expanded_independent.2.2.1

#print axioms tuple1
#print axioms marked_cut_eq
#print axioms power_cut_eq
#print axioms coded_original_independent
end
end ATG.GrammarVPVCodedLK
