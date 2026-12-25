import PaperISparseCutUniqueness1075
import PaperISparseReferenceAdapter1074
import BinaryPVInheritedInduction

/-! The same actual sparse H_s and T_s translated to the literal
one-sorted binary formed PV language. Numeric binders use the manuscript's
unary-measured convention (binary length); string binders are canonical
bits. Both the full formed open PIND and the inherited term-bounded
ordinary induction extension have already been verified in the same
standard and binary-length-cut structures. -/
namespace PaperI.SparseBinary1075
open PaperI.Native PaperI.SparseReference1074 PaperI.SparsePair1073
open PaperI.SparseSyntax1074 PaperI.SparseStandard1074 PaperI.SparseContradiction1074
open PaperI.SparseCutSuccess1074 PaperI.SparseCutUniqueness1075
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge
open ATG.BinaryPVCompositional ATG.BinaryPVInheritedInduction
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def Hbinary (s a:Nat)(R:Code):Form 0:=closed (H s a (markedCode .search R))
def Tbinary (s a:Nat)(R:Code):Form 0:=closed (T s a (markedCode .search R))
def LowerBinary (s a:Nat)(R:Code):Form 0:=.not (Tbinary s a R)

theorem Hbinary_standard (s a:Nat)(R:Code)(href:Reference s R a):
    Holds standardStructure Fin.elim0 (Hbinary s a R):=by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact standard_H s a R href _ _

theorem Hbinary_cut (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    ¬Holds cutStructure Fin.elim0 (Hbinary s a R):=by
  intro h
  exact cut_H_false s a R href hs _ _ ((compile_exact concreteBridge _ _ _ _).mp h)

theorem Tbinary_standard (s a:Nat)(R:Code)(href:Reference s R a):
    ¬Holds standardStructure Fin.elim0 (Tbinary s a R):=by
  intro h
  exact standard_T_false s a R href _ _ ((compile_exact standardBridge _ _ _ _).mp h)

theorem Tbinary_cut (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    Holds cutStructure Fin.elim0 (Tbinary s a R):=by
  apply (compile_exact concreteBridge _ _ _ _).mpr
  exact cut_T s a R href hs _ _

theorem Hbinary_independent (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    ¬ExtendedProvable (Hbinary s a R)∧¬ExtendedProvable (.not (Hbinary s a R)):=
  extended_independent _ (Hbinary_standard s a R href) (Hbinary_cut s a R href hs)

theorem lowerBinary_independent (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s):
    ¬ExtendedProvable (LowerBinary s a R)∧¬ExtendedProvable (.not (LowerBinary s a R)):=by
  apply extended_independent
  · exact Tbinary_standard s a R href
  · intro h
    exact h (Tbinary_cut s a R href hs)

/-- No assumption of P≠NP, or uncompiled reference-machine premise:
the already physically constructed fixed native reference supplies
the actual finite literal code and ordinary fixed exponent. -/
theorem sparse_PV1_independent (s:Nat)(hs:1≤s):
    ∃ (R:Code)(a:Nat),Reference s R a ∧
      (¬ExtendedProvable (Hbinary s a R)∧¬ExtendedProvable (.not (Hbinary s a R)))∧
      (¬ExtendedProvable (LowerBinary s a R)∧¬ExtendedProvable (.not (LowerBinary s a R))) :=by
  obtain ⟨R,a,h⟩:=native_reference_pair s
  exact ⟨R,a,h,Hbinary_independent s a R h hs,lowerBinary_independent s a R h hs⟩

#print axioms Hbinary_standard
#print axioms Hbinary_cut
#print axioms Tbinary_standard
#print axioms Tbinary_cut
#print axioms Hbinary_independent
#print axioms lowerBinary_independent
#print axioms sparse_PV1_independent
end
end PaperI.SparseBinary1075
