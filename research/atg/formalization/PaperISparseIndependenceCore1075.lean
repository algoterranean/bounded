import PaperISparseReferenceAdapter1074
import PaperISparseContradiction1074
import PaperISparseCutSuccess1074
import MonotoneTV0

namespace PaperI.SparseIndependenceCore1075
open PaperI.Native PaperI.SparsePair1073 PaperI.SparseSyntax1074
open ATG.PaperII.Loader
open PaperI.SparseStandard1074 PaperI.SparseContradiction1074 PaperI.SparseCutSuccess1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.PowerGrammarHorizon ATG.MonotoneTV0
noncomputable section
set_option maxHeartbeats 700000

/-- Independent lower statements, using the actual syntactic proof calculus. -/
def Independent (A:Theory)(p:FullFormula):Prop:=
  ¬Provable A p ∧ ¬Provable A (.not p)

/-- Both lower statements have their advertised standard/cut profiles.
The remaining premise is only the cut's actual no-Failure property, proved
separately; no internal equivalence H↔¬T is assumed. -/
theorem transfer (A:Theory)(hStd:Satisfies stdCanonical A)(hCut:Satisfies canonicalCut A)
    (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s)
    (hfalse:∀ ν σ,¬Holds canonicalCut ν σ (H s a (markedCode .search R))):
    Independent A (H s a (markedCode .search R)) ∧
      Independent A (.not (T s a (markedCode .search R))) :=by
  let ns:NEnv stdCanonical:=fun _=>stdCanonical.zero
  let ss:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  let nc:NEnv canonicalCut:=fun _=>canonicalCut.zero
  let sc:SEnv canonicalCut:=fun _=>refCut R
  refine ⟨?_,?_⟩
  · exact actual_independence stdCanonical canonicalCut hStd hCut ns ss nc sc
      (standard_H s a R href ns ss) (hfalse nc sc)
  · exact actual_independence stdCanonical canonicalCut hStd hCut ns ss nc sc
      (standard_T_false s a R href ns ss) (fun h=>h (cut_T s a R href hs nc sc))

theorem transfer_TV0 (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s)
    (hfalse:∀ ν σ,¬Holds canonicalCut ν σ (H s a (markedCode .search R))):
    Independent TV0Axiom (H s a (markedCode .search R)) ∧
      Independent TV0Axiom (.not (T s a (markedCode .search R))) :=
  transfer TV0Axiom std_satisfies_TV0 cut_satisfies_TV0 s a R href hs hfalse

theorem transfer_V0 (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s)
    (hfalse:∀ ν σ,¬Holds canonicalCut ν σ (H s a (markedCode .search R))):
    Independent V0.Axiom (H s a (markedCode .search R)) ∧
      Independent V0.Axiom (.not (T s a (markedCode .search R))) :=
  transfer V0.Axiom std_satisfies_V0 canonicalCut_satisfies_V0 s a R href hs hfalse

#print axioms transfer
#print axioms transfer_TV0
#print axioms transfer_V0
end
end PaperI.SparseIndependenceCore1075
