import PaperIISourceRecursionClockPlan
import PaperIIPCMRunSearchFull
import PaperIISourceRecRemaining
set_option maxHeartbeats 700000
namespace ATG.PaperII.SourceRecursionUniformFinish
open PaperI.Native PCMKernelClosure PCMClocked
open SourceNativeEnv SourceRecursionPlan
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVFormation ATG.GrammarVPVBase
open ATG.GrammarVPVLanguage
noncomputable section

/-- An actual native routine correct on the typed external inputs is
enough for a UniformOp. The existing genuine arbitrary-routine native
interpreter, marker strip, left projection and externalization make a
total represented raw function on *all* words including malformed ones.
No need to falsely claim the original typed routine succeeds on them. -/
theorem uniform_of_typed_machine {k:Nat}{arg:Fin k→Ty}
    (g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)(t:Base (prepend arg))
    (r:PCMEnum.Routine)
    (hr:∀ (n:Nat)(x:Env arg),searchValue r (mark (external n x))=mark (recState g h t x n)):
    UniformOp (recOp g (callH h) t.op) := by
  let f : Word→Word := fun w=>left (strip (searchRaw r (externalize w)))
  have h1:WRep (fun w=>searchRaw r (externalize w)):=
    PCMWordCompFull.wordComp _ _ (PCMRunSearchFull.runSearch r) externalize_rep
  have h2:WRep (fun w=>strip (searchRaw r (externalize w))):=
    PCMWordCompFull.wordComp _ _ PCMStrip.strip_rep h1
  have hf:WRep f:=PCMWordCompFull.wordComp _ _ PCMLeft.left_rep h2
  refine ⟨f,hf,?_⟩
  intro a
  let n:Nat:=a 0
  let x:Env arg:=tail a
  have ha:extend n x=a:=extend_tail a
  rw [←ha]
  change f (encodeEnv (extend n x))=encodeCar .str (recurse g (callH h) t.op x n)
  unfold f
  rw [externalize_exact]
  change left (strip (searchValue r (mark (external n x))))=_
  rw [hr,show strip (mark (recState g h t x n))=recState g h t x n by simp [strip,unmark_mark]]
  unfold recState stateWord
  rw [left_pair]

/-- Complete the genuine native formation recursion premise from a
routine constructor on typed inputs. This is a composition theorem,
not the native constructor itself. -/
theorem native_recursion_of_typed_compiler
    (H:∀ {k:Nat}{arg:Fin k→Ty}(g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)
      (t:Base (prepend arg)), UniformOp g→UniformOp h→
      ∃ r:PCMEnum.Routine,∀ n x,searchValue r (mark (external n x))=mark (recState g h t x n)):
    SourceRecRemaining.UniformRecursion := by
  intro k arg f h t hf hh
  obtain ⟨r,hr⟩:=H (realizeCode f) (realizeCode h) t hf hh
  exact uniform_of_typed_machine (realizeCode f) (realizeCode h) t r hr

end
end ATG.PaperII.SourceRecursionUniformFinish
#print axioms ATG.PaperII.SourceRecursionUniformFinish.uniform_of_typed_machine
#print axioms ATG.PaperII.SourceRecursionUniformFinish.native_recursion_of_typed_compiler
