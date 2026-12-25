import PaperISparseIndependenceCore1075
import PaperISparseCutUniqueness1075

/-! Rev941 Theorem 10.1, actual sparse fixed-time lower independence.
Here b=[false], all marked raw words, every independently fixed s≥1.
The same fixed reference literal is used in the two sentences, standard
model, and common cut. No SAT consequence or internal H↔¬T is asserted. -/
namespace PaperI.SparseIndependence1075
open PaperI.Native PaperI.SparsePair1073 PaperI.SparseSyntax1074
open ATG.PaperII.Loader
open PaperI.SparseIndependenceCore1075 PaperI.SparseCutUniqueness1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATG.MonotoneTV0
noncomputable section
set_option maxHeartbeats 700000

theorem sparse_independent_of_reference (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    (Independent TV0Axiom (H s a (markedCode .search R)) ∧
      Independent TV0Axiom (.not (T s a (markedCode .search R)))) ∧
    (Independent V0.Axiom (H s a (markedCode .search R)) ∧
      Independent V0.Axiom (.not (T s a (markedCode .search R)))) :=
  ⟨transfer_TV0 s a R href hs (cut_H_false s a R href hs),
    transfer_V0 s a R href hs (cut_H_false s a R href hs)⟩

/-- The same canonical standard model and the same arithmetic-initial cut
work for all separately fixed degrees and both literal sentences. -/
theorem sparse_fixed_time_independent (s:Nat)(hs:1≤s):
    ∃ R:Code,∃ a:Nat,Reference s R a ∧
      (Independent TV0Axiom (H s a (markedCode .search R)) ∧
        Independent TV0Axiom (.not (T s a (markedCode .search R)))) ∧
      (Independent V0.Axiom (H s a (markedCode .search R)) ∧
        Independent V0.Axiom (.not (T s a (markedCode .search R)))) :=by
  obtain ⟨R,a,h⟩:=PaperI.SparseReference1074.native_reference_pair s
  exact ⟨R,a,h,sparse_independent_of_reference s a R h hs⟩

/-- Explicit model profiles: all literal positive and negative results use
actual supplied histories, not merely a missing-trace obstruction. -/
theorem sparse_model_profiles (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    (∀ ν σ,Holds stdCanonical ν σ (H s a (markedCode .search R)) ∧
      ¬Holds stdCanonical ν σ (T s a (markedCode .search R))) ∧
    (∀ ν σ,¬Holds canonicalCut ν σ (H s a (markedCode .search R)) ∧
      Holds canonicalCut ν σ (T s a (markedCode .search R))) :=
  ⟨fun ν σ=>⟨PaperI.SparseStandard1074.standard_H s a R href ν σ,
    PaperI.SparseContradiction1074.standard_T_false s a R href ν σ⟩,
    fun ν σ=>⟨cut_H_false s a R href hs ν σ,
      PaperI.SparseCutSuccess1074.cut_T s a R href hs ν σ⟩⟩

#print axioms sparse_independent_of_reference
#print axioms sparse_fixed_time_independent
#print axioms sparse_model_profiles
end
end PaperI.SparseIndependence1075
