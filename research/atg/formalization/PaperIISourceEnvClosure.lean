import PaperIISourceNativeEnv
import PaperIISourceFiniteEnv

/-! Actual uniform native compilation implies coordinate closure for
the literal typed source hull. Each fixed standard arity is packed
using the genuine ConePack format; no model-internal collection of
unboundedly many representative indices is presumed. -/
namespace ATG.PaperII.SourceEnvClosure
open PaperI.Native PCMKernelClosure
open SourceModel SourceMarkerClosure SaturatedSourceHull
open SourceNativeClosure SourceFiniteEnv SourceNativeEnv LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes
abbrev Bits := PaperI.Native.Bits

theorem typed_encode (U : Large Bits) (g : Nat→SourceModel.Routine) {s : Ty}
    (r : Bits→Car s) :
    TypedRep U g s r ↔ Represented U g (fun x=>encodeCar s (r x)) := by
  cases s <;> rfl

theorem env_rep (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    {k : Nat} {arg : Fin k→Ty}
    (r : (j : Fin k)→Bits→Car (arg j)) (hr:∀ j,TypedRep U g (arg j) (r j)) :
    Represented U g (fun x=>encodeEnv (fun j=>r j x)) :=
  finite_ofFn U g hg (fun j x=>encodeCar (arg j) (r j x)) (fun j=>(typed_encode U g (r j)).mp (hr j))

theorem uniform_closed (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    {k : Nat} {arg : Fin k→Ty} {s : Ty} {f : Op k arg s} (hf:UniformOp f) :
    ClosedOp U g f := by
  rintro r hr
  obtain ⟨h,hh,he⟩:=hf
  have hp:=wrep_closed U g hg h hh _ (env_rep U g hg r hr)
  apply (typed_encode U g _).mpr
  apply rep_saturate U g hp
  exact U.mono (fun x _=>(he (fun j=>r j x)).symm) U.whole

#print axioms typed_encode
#print axioms env_rep
#print axioms uniform_closed
end ATG.PaperII.SourceEnvClosure
