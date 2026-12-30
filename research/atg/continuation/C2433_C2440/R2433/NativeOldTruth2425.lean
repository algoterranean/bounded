import PaperINativeFormula
import MonotoneTV0
import PaperIIIDeductiveLattice

/-! Exact archived old-language truth augmentation, with the actual
canonical finite strings and actual historical raw-list model. This
small dependency extraction does not assume model elementarity or the
positive PCM model; it proves the standard coordinate comparison needed
by NativeWeakIndependence. -/
namespace PaperI.Seven.NativeOldTruth2425
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.MonotoneTV0 ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.NativeFormula
noncomputable section

def TrueOldBoundedAxiom (z : FullFormula) : Prop :=
  ∃ phi : Formula, z = .bounded phi ∧
    ∀ n : NEnv listModel, ∀ s : SEnv listModel, Eval listModel n s phi

def OldTruthExtension (T : Theory) : Theory := fun z => T z ∨ TrueOldBoundedAxiom z

theorem std_term_compare (n : NEnv stdCanonical) (s : SEnv stdCanonical) (t : NTerm) :
    evalTerm stdCanonical n s t = evalTerm listModel n (fun i => (s i).val) t := by
  induction t <;> simp_all [evalTerm,listModel,stdCanonical]

/-- The direction needed for the actual coordinate-preservation proof
    also works with string equality, using canonical subtype extensionality. -/
theorem std_bounded_compare (n : NEnv stdCanonical) (s : SEnv stdCanonical) (p : Formula) :
    Eval stdCanonical n s p ↔ Eval listModel n (fun i => (s i).val) p := by
  induction p generalizing n with
  | falsum|truth => rfl
  | eq a b|le a b => simp only [Eval,std_term_compare] <;> rfl
  | strEq i j => simp only [Eval]; exact ⟨fun h=>congrArg Subtype.val h,Subtype.ext⟩
  | bit t i => simp only [Eval,std_term_compare]; simp [stdCanonical,listModel,rawBit,List.getD_eq_getElem?_getD]
  | not p ih => simp only [Eval,ih]
  | and p q ih ih'|or p q ih ih'|implies p q ih ih' => simp only [Eval,ih,ih']
  | allLE t p ih|someLE t p ih => simp only [Eval,std_term_compare,ih]; rfl

theorem std_true_old_bounded : Satisfies stdCanonical TrueOldBoundedAxiom := by
  intro z hz n s
  rcases hz with ⟨phi,rfl,hphi⟩
  change Eval stdCanonical n s phi
  exact (std_bounded_compare n s phi).mpr (hphi n _)

theorem std_augmented_TV0 : Satisfies stdCanonical (OldTruthExtension TV0Axiom) := by
  intro z hz n s
  rcases hz with hv | ht
  · exact ATG.MonotoneTV0.std_satisfies_TV0 z hv n s
  · exact std_true_old_bounded z ht n s

/-- Any proof inclusion of literal theories extends when the target
already contains every standard-true old bounded matrix as an axiom. -/
theorem extension_inclusion {T U : Theory}
    (inc : ∀ p, Provable T p → Provable U p)
    (truth : ∀ p,TrueOldBoundedAxiom p→U p) :
    ∀ p, Provable (OldTruthExtension T) p → Provable U p := by
  intro p h
  apply derives_replace _ h
  intro f hf
  rcases hf with ht | ha
  · exact inc _ (.axiomOf ht)
  · exact .axiomOf (truth _ ha)

#print axioms std_term_compare
#print axioms std_bounded_compare
#print axioms std_true_old_bounded
#print axioms std_augmented_TV0
#print axioms extension_inclusion
end
end PaperI.Seven.NativeOldTruth2425
