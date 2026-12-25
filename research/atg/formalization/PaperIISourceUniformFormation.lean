import PaperIISourceUniformMatrix

/-! Uniform compilation follows the actual intrinsic CN formation
syntax, rather than using bare coordinate closure as an illicit
uniform family compiler. Each remaining compiler premise is an
explicit operation on a finite standard code or matrix, not a
model-theoretic totality assertion. -/
namespace ATG.PaperII.SourceUniformFormation
open PaperI.Native PCMKernelClosure
open SourceNativeEnv SourceUniformMatrix SourceEnvClosure SourceFiniteEnv
open SourceModel SourceMarkerClosure SaturatedSourceHull LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVBase
open ATG.GrammarVPVSchemes ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
abbrev Bits := PaperI.Native.Bits

structure UniformKernels : Prop where
  zero : UniformOp (realizeCode Code.zero)
  one : UniformOp (realizeCode Code.one)
  plus : UniformOp (realizeCode Code.plus)
  times : UniformOp (realizeCode Code.times)
  len : UniformOp (realizeCode Code.len)
  pd : UniformOp (realizeCode Code.pd)
  fSE : UniformOp (realizeCode Code.fSE)
  le : UniformOp leOp
  bit : UniformOp bitOp
  comprehension : ∀ {k} {arg:Fin k→Ty} (p:CMatrix (k+1) (prepend arg)) (t:Base arg),
    UniformMatrix (realizeMatrix p)→UniformOp (realizeCode (.comp p t))
  minimum : ∀ {k} {arg:Fin k→Ty} (p:CMatrix (k+1) (prepend arg)) (t:Base arg),
    UniformMatrix (realizeMatrix p)→UniformOp (realizeCode (.mini p t))
  recursion : ∀ {k} {arg:Fin k→Ty} (f:Code k arg .str)
    (h:Code (k+2) (StepCtx arg) .str) (t:Base (prepend arg)),
      UniformOp (realizeCode f)→UniformOp (realizeCode h)→UniformOp (realizeCode (.recursion f h t))

mutual
theorem code_uniform (K:UniformKernels) :
    {k : Nat}→{ctx:Fin k→Ty}→{s:Ty}→(c:Code k ctx s)→UniformOp (realizeCode c)
  | _,_,_,.zero=>K.zero
  | _,_,_,.one=>K.one
  | _,_,_,.plus=>K.plus
  | _,_,_,.times=>K.times
  | _,_,_,.len=>K.len
  | _,_,_,.pd=>K.pd
  | _,_,_,.fSE=>K.fSE
  | _,_,_,.comp p t=>K.comprehension p t (SourceUniformMatrix.matrix_uniform (realizeMatrix p) (formed_matrix K p))
  | _,_,_,.mini p t=>K.minimum p t (SourceUniformMatrix.matrix_uniform (realizeMatrix p) (formed_matrix K p))
  | _,_,_,.recursion a b t=>K.recursion a b t (code_uniform K a) (code_uniform K b)
theorem formed_term (K:UniformKernels) :
    {k:Nat}→{ctx:Fin k→Ty}→{s:Ty}→(t:CTerm k ctx s)→NativeTerms (realizeTerm t)
  | _,_,_,@CTerm.var k ctx j=>trivial
  | _,_,_,@CTerm.app k n ctx arg s c ts=>⟨code_uniform K c,fun j=>formed_term K (ts j)⟩
theorem formed_matrix (K:UniformKernels) :
    {k:Nat}→{ctx:Fin k→Ty}→(p:CMatrix k ctx)→NativeMatrices (realizeMatrix p)
  | _,_,CMatrix.falsum=>trivial
  | _,_,CMatrix.equal a b=>⟨formed_term K a,formed_term K b⟩
  | _,_,CMatrix.le a b=>by
    refine ⟨⟨K.le,?_⟩,⟨K.one,fun j=>Fin.elim0 j⟩⟩
    intro j
    fin_cases j
    · exact formed_term K a
    · exact formed_term K b
  | _,_,CMatrix.bit a b=>by
    refine ⟨⟨K.bit,?_⟩,⟨K.one,fun j=>Fin.elim0 j⟩⟩
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · exact formed_term K a
    · exact formed_term K b
  | _,_,CMatrix.impl a b=>⟨formed_matrix K a,formed_matrix K b⟩
end

theorem formed_matrix_uniform (K:UniformKernels)
    {k:Nat} {ctx:Fin k→Ty} (p:CMatrix k ctx) : UniformMatrix (realizeMatrix p) :=
  SourceUniformMatrix.matrix_uniform _ (formed_matrix K p)

theorem formed_term_uniform (K:UniformKernels)
    {k:Nat} {ctx:Fin k→Ty} {s:Ty} (t:CTerm k ctx s) : UniformTerm (realizeTerm t) :=
  SourceUniformMatrix.term_uniform _ (formed_term K t)

def uniform_cn (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g) (K:UniformKernels) :
    CNClosed U g :=
  ⟨const_rep U g hg [],fun c=>uniform_closed U g hg (code_uniform K c),
    uniform_closed U g hg K.le,uniform_closed U g hg K.bit⟩

#print axioms code_uniform
#print axioms formed_term
#print axioms formed_matrix
#print axioms formed_matrix_uniform
#print axioms formed_term_uniform
#print axioms uniform_cn
end ATG.PaperII.SourceUniformFormation
