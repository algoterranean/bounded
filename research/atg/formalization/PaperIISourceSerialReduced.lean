import PaperIISourceSerialPlus
/-! Literal theorem with unary addition closure now actually
discharged, not assumed. Existing genuine remaining kernels and
actual LCC obligations unchanged. -/
namespace ATG.PaperII.SourceSerialReduced
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.SourceSerialPlus ATG.PaperII.SourceReducedClosure
open ATG.PaperII.SaturatedSourceHull ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.StandardNativeDecision
open ATG.GrammarVPVFormation ATG.GrammarVPVBase ATG.GrammarVPVSorted
open ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVLanguage
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
abbrev Bits := PaperI.Native.Bits

structure RemainingAfterPlus (U:Large Bits) (g:Nat→Routine) : Prop where
  times : ClosedOp U g (realizeCode Code.times)
  fSE : ClosedOp U g (realizeCode Code.fSE)
  le : ClosedOp U g leOp
  bit : ClosedOp U g bitOp
  comprehension : ∀ {k} {arg:Fin k→Ty} (p:CMatrix (k+1) (prepend arg)) (t:Base arg),
    ClosedMatrix U g (realizeMatrix p)→ClosedOp U g (realizeCode (.comp p t))
  minimum : ∀ {k} {arg:Fin k→Ty} (p:CMatrix (k+1) (prepend arg)) (t:Base arg),
    ClosedMatrix U g (realizeMatrix p)→ClosedOp U g (realizeCode (.mini p t))
  recursion : ∀ {k} {arg:Fin k→Ty} (f:Code k arg .str)
    (h:Code (k+2) (StepCtx arg) .str) (t:Base (prepend arg)),
      ClosedOp U g (realizeCode f)→ClosedOp U g (realizeCode h)→ClosedOp U g (realizeCode (.recursion f h t))

def afterPlus (U:Large Bits) (g:Nat→Routine) (hg:Covers g) (K:RemainingAfterPlus U g) : RemainingKernels U g :=
  ⟨plus_closed U g hg,K.times,K.fSE,K.le,K.bit,K.comprehension,K.minimum,K.recursion⟩

theorem afterPlus_iff (U:Large Bits) (g:Nat→Routine) (hg:Covers g) :
    RemainingAfterPlus U g ↔ RemainingKernels U g :=
  ⟨afterPlus U g hg,fun K=>⟨K.times,K.fSE,K.le,K.bit,K.comprehension,K.minimum,K.recursion⟩⟩

theorem literal_afterPlus (P:Problem) (hg:Covers P.g) (hh:Covers P.h)
    (K:RemainingAfterPlus P.U P.g) (R:RemainingRecords P) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_reduced P hg hh (afterPlus P.U P.g hg K) R hn

#print axioms afterPlus_iff
#print axioms literal_afterPlus
end ATG.PaperII.SourceSerialReduced
