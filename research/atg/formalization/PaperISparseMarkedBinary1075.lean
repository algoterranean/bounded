import PaperISparseMarkedEquiv1075
import PaperISparseUniversal1075

/-! Direct literal binary independence of the explicitly marked-input,
c≥1 versions of the manuscript formulas. The compiler translates their
actual syntax, not an arbitrary standard-equivalent replacement. -/
namespace PaperI.SparseMarkedBinary1075
open PaperI.Native PaperI.SparseReference1074 PaperI.SparsePair1073
open PaperI.SparseMarkedEquiv1075 PaperI.SparseUniversal1075
open PaperI.SparseStandard1074 PaperI.SparseContradiction1074 PaperI.SparseCutSuccess1074 PaperI.SparseCutUniqueness1075
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge
open ATG.BinaryPVCompositional ATG.BinaryPVInheritedInduction
open ATG.StandardV0 ATG.CanonicalStrings
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def HmarkedBinary (s a:Nat)(R:Code):Form 0:=closed (markedH s a (markedCode .search R))
def TmarkedBinary (s a:Nat)(R:Code):Form 0:=closed (markedT s a (markedCode .search R))
def LowerMarkedBinary (s a:Nat)(R:Code):Form 0:=.not (TmarkedBinary s a R)

theorem Hmarked_standard (s a:Nat)(R:Code)(href:Reference s R a):
    Holds standardStructure Fin.elim0 (HmarkedBinary s a R):=by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact (marked_H_model _ std_satisfies_V0 _ _ _ _ _).mp (standard_H s a R href _ _)

theorem Hmarked_cut (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    ¬Holds cutStructure Fin.elim0 (HmarkedBinary s a R):=by
  intro h
  exact cut_H_false s a R href hs _ _
    ((marked_H_model _ canonicalCut_satisfies_V0 _ _ _ _ _).mpr ((compile_exact concreteBridge _ _ _ _).mp h))

theorem Tmarked_standard (s a:Nat)(R:Code)(href:Reference s R a):
    ¬Holds standardStructure Fin.elim0 (TmarkedBinary s a R):=by
  intro h
  exact standard_T_false s a R href _ _
    ((marked_T_model _ std_satisfies_V0 _ _ _ _ _).mpr ((compile_exact standardBridge _ _ _ _).mp h))

theorem Tmarked_cut (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    Holds cutStructure Fin.elim0 (TmarkedBinary s a R):=by
  apply (compile_exact concreteBridge _ _ _ _).mpr
  exact (marked_T_model _ canonicalCut_satisfies_V0 _ _ _ _ _).mp (cut_T s a R href hs _ _)

theorem sparse_marked_PV1 (s:Nat)(hs:1≤s):
    ∃ (R:Code)(a:Nat),Reference s R a∧
      (¬ExtendedProvable (HmarkedBinary s a R)∧¬ExtendedProvable (.not (HmarkedBinary s a R)))∧
      (¬ExtendedProvable (LowerMarkedBinary s a R)∧¬ExtendedProvable (.not (LowerMarkedBinary s a R))):=by
  obtain ⟨R,a,h⟩:=native_reference_pair s
  refine ⟨R,a,h,extended_independent _ (Hmarked_standard s a R h) (Hmarked_cut s a R h hs),
    extended_independent _ (Tmarked_standard s a R h) ?_⟩
  intro h'
  exact h' (Tmarked_cut s a R h hs)

theorem sparse_marked_true_universal (s:Nat)(hs:1≤s):
    ∃ (R:Code)(a:Nat),Reference s R a∧
      (¬RichProvable (HmarkedBinary s a R)∧¬RichProvable (.not (HmarkedBinary s a R)))∧
      (¬RichProvable (LowerMarkedBinary s a R)∧¬RichProvable (.not (LowerMarkedBinary s a R))):=by
  obtain ⟨R,a,h⟩:=native_reference_pair s
  refine ⟨R,a,h,rich_independent _ (Hmarked_standard s a R h) (Hmarked_cut s a R h hs),
    rich_independent _ (Tmarked_standard s a R h) ?_⟩
  intro h'
  exact h' (Tmarked_cut s a R h hs)

#print axioms Hmarked_standard
#print axioms Hmarked_cut
#print axioms Tmarked_standard
#print axioms Tmarked_cut
#print axioms sparse_marked_PV1
#print axioms sparse_marked_true_universal
end
end PaperI.SparseMarkedBinary1075
