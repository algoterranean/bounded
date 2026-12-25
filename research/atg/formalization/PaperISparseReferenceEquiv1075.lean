import PaperISparseLiteralReference1075
import LiteralOpenCompleteness

/-! Actual V0 derivability of equivalence between the two legitimate
methods of naming the fixed literal reference in the manuscript's sparse
formula. We use the previously kernel-checked full literal completeness
theorem, not an assumed completeness or transfer from standard truth. -/
namespace PaperI.SparseReferenceEquiv1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.SparseSyntax1074 PaperI.SparseLiteralReference1075
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1000000

def iffF (p q:FullFormula):FullFormula:=.and (.implies p q) (.implies q p)

theorem H_reference_equivalence (s a:Nat)(R:Code):
    Provable V0.Axiom (iffF (H s a (markedCode .search R)) (Hguarded s a (markedCode .search R))):=by
  apply (literal_complete _ _).mpr
  intro M HM ν σ
  have h:=fixed_guarded_H M HM s a R ν σ
  exact ⟨h.mp,h.mpr⟩

theorem T_reference_equivalence (s a:Nat)(R:Code):
    Provable V0.Axiom (iffF (T s a (markedCode .search R)) (Tguarded s a (markedCode .search R))):=by
  apply (literal_complete _ _).mpr
  intro M HM ν σ
  have h:=fixed_guarded_T M HM s a R ν σ
  exact ⟨h.mp,h.mpr⟩

theorem stronger_reference_H (T':Theory)(hT:∀p,V0.Axiom p→T' p)(s a:Nat)(R:Code):
    Provable T' (H s a (markedCode .search R))↔Provable T' (Hguarded s a (markedCode .search R)):=by
  have h:Provable T' (iffF (H s a (markedCode .search R)) (Hguarded s a (markedCode .search R))):=
    derives_mono hT (H_reference_equivalence s a R)
  exact ⟨fun p=>Derives.impE (Derives.andEL h) p,fun p=>Derives.impE (Derives.andER h) p⟩

theorem stronger_reference_T (T':Theory)(hT:∀p,V0.Axiom p→T' p)(s a:Nat)(R:Code):
    Provable T' (T s a (markedCode .search R))↔Provable T' (Tguarded s a (markedCode .search R)):=by
  have h:Provable T' (iffF (T s a (markedCode .search R)) (Tguarded s a (markedCode .search R))):=
    derives_mono hT (T_reference_equivalence s a R)
  exact ⟨fun p=>Derives.impE (Derives.andEL h) p,fun p=>Derives.impE (Derives.andER h) p⟩

#print axioms H_reference_equivalence
#print axioms T_reference_equivalence
#print axioms stronger_reference_H
#print axioms stronger_reference_T
end
end PaperI.SparseReferenceEquiv1075
