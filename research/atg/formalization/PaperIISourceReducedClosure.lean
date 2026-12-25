import PaperIISourceDegree
/-! Literal Paper II independence with fewer source closure hypotheses.
Four primitive native functions and marker closure are discharged by
actual machines. Only genuine remaining programming kernels and
explicit fair controller/record production remain premises. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceReducedClosure
open PaperI.Native ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.SourceEnumeration ATG.PaperII.SourceDegree
open ATG.PaperII ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralNativeSentence
open ATG.PaperII.LiteralStandardSeparation ATG.PaperII.StandardNativeDecision
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVBase
open ATG.GrammarVPVLanguage ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
abbrev Bits := PaperI.Native.Bits

/-- Remaining programmer's closure operations, not an assumption
that every arbitrary polynomial-output function is computable.
The bounded loop clauses must compile genuine iteration, not make
external choice of different programs for each nonstandard index. -/
structure RemainingKernels (U : Large Bits) (g : Nat→Routine) : Prop where
  plus : ClosedOp U g (realizeCode Code.plus)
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

mutual
theorem kernel_code (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (K:RemainingKernels U g) :
    {k : Nat}→{ctx:Fin k→Ty}→{s:Ty}→(c:Code k ctx s)→ClosedOp U g (realizeCode c)
  | _,_,_,.zero=>SourceUnaryClosure.zero_closed U g hg
  | _,_,_,.one=>SourceUnaryClosure.one_closed U g hg
  | _,_,_,.plus=>K.plus
  | _,_,_,.times=>K.times
  | _,_,_,.len=>SourceUnaryClosure.len_closed U g hg
  | _,_,_,.pd=>SourceUnaryClosure.pred_closed U g hg
  | _,_,_,.fSE=>K.fSE
  | _,_,_,.comp p t=>K.comprehension p t (kernel_matrix U g hg K p)
  | _,_,_,.mini p t=>K.minimum p t (kernel_matrix U g hg K p)
  | _,_,_,.recursion a b t=>K.recursion a b t (kernel_code U g hg K a) (kernel_code U g hg K b)
theorem kernel_term (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (K:RemainingKernels U g) :
    {k:Nat}→{ctx:Fin k→Ty}→{s:Ty}→(t:CTerm k ctx s)→ClosedTerm U g (realizeTerm t)
  | _,_,_,@CTerm.var k ctx j=>trivial
  | _,_,_,@CTerm.app k n ctx arg s c ts=>⟨kernel_code U g hg K c,fun j=>kernel_term U g hg K (ts j)⟩
theorem kernel_matrix (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (K:RemainingKernels U g) :
    {k:Nat}→{ctx:Fin k→Ty}→(p:CMatrix k ctx)→ClosedMatrix U g (realizeMatrix p)
  | _,_,CMatrix.falsum=>trivial
  | _,_,CMatrix.equal a b=>⟨kernel_term U g hg K a,kernel_term U g hg K b⟩
  | _,_,CMatrix.le a b=>by
    refine ⟨⟨K.le,?_⟩,⟨SourceUnaryClosure.one_closed U g hg,fun j=>Fin.elim0 j⟩⟩
    intro j
    fin_cases j
    · exact kernel_term U g hg K a
    · exact kernel_term U g hg K b
  | _,_,CMatrix.bit a b=>by
    refine ⟨⟨K.bit,?_⟩,⟨SourceUnaryClosure.one_closed U g hg,fun j=>Fin.elim0 j⟩⟩
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · exact kernel_term U g hg K a
    · exact kernel_term U g hg K b
  | _,_,CMatrix.impl a b=>⟨kernel_matrix U g hg K a,kernel_matrix U g hg K b⟩
end

def cnClosure (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (K:RemainingKernels U g) :
    CNClosed U g :=
  ⟨represented_empty U g hg,kernel_code U g hg K,K.le,K.bit⟩

/-- Only the actual controller and polynomially bounded trace/clock
constructors remain. The common source-class and ordinary exponent
are discharged by explicit actual native routines. -/
structure RemainingRecords (P : Problem) : Prop where
  representedCode : Represented P.U P.g (fun x=>ATG.PaperII.Loader.markedCode .decision (code P x))
  representedTime : ∀ i C D,RepresentedNat P.U P.g (timeName P i C D)
  representedTrace : ∀ i C D,Represented P.U P.g (traceName P i C D)
  representedClock : ∀ i C D,Represented P.U P.g (clockName P i C D)

def recordClosure (P : Problem) (hg:Covers P.g) (hh:Covers P.h) (R:RemainingRecords P) :
    CanonicalClosure P :=
  ⟨(covered_pair P.U P.g P.h hg hh).1,(covered_pair P.U P.g P.h hg hh).2,
    R.representedCode,degree_rep P.U P.g hg,R.representedTime,R.representedTrace,R.representedClock⟩

/-- The literal result now involves the actual nativeNames, not an
abstract parser naming premise. The native compiler obligations
listed in RemainingKernels/RemainingRecords and actual LCC Problem
are explicitly still required. -/
theorem literal_reduced (P : Problem) (hg:Covers P.g) (hh:Covers P.h)
    (K:RemainingKernels P.U P.g) (R:RemainingRecords P) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_two_sided _ P (recordClosure P hg hh R) (marker_closed P.U P.g hg) (cnClosure P.U P.g hg K) hn

#print axioms kernel_code
#print axioms kernel_term
#print axioms kernel_matrix
#print axioms cnClosure
#print axioms recordClosure
#print axioms literal_reduced
end ATG.PaperII.SourceReducedClosure
