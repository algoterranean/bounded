import PaperIVLocalSymbolicCode1082

/-! The generic exact compiler also remains exact on the actual binary
length-cut structure. Old bounded formula truth is evaluated using the
canonical old model and its checked Łoś theorem, not a truth oracle. -/
namespace ATG.PaperIVLocal1082
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVConcreteBridge ATG.BinaryPVFOL ATG.BinaryPVCNCompiler
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.NonstandardArithmetic Filter
noncomputable section
set_option maxHeartbeats 2000000

theorem test_cut_exact {n:Nat}(p:Formula)(a b:Map n)(x:Env cutStructure n):
 value cutStructure (test a b p) x=cutStructure.func .succ (fun _=>cutStructure.func .zero Fin.elim0) ↔
 Eval canonicalCut (nEnv concreteBridge x a) (sEnv concreteBridge x b) p := by
 let f:Fin n→Nat→Nat:=fun j=>ATG.BinaryPVCut.rep (x j).val
 have hf:∀ j,Retained (f j):=fun j=>retained_rep (x j)
 have he:x=tenv f hf:=by
   funext j;apply Subtype.ext;exact (rep_exact _).symm
 rw [he]
 let nr:NR:=fun j i=>(ATG.BinaryPVFormation.evalTerm (a j) (fun k=>f k i)).size
 let sr:SR:=fun j i=>(ATG.BinaryPVFormation.evalTerm (b j) (fun k=>f k i)).bits
 have hn:Nrep nr=canonicalInclusion.nImage (nEnv concreteBridge (tenv f hf) a):=by
   funext j
   change ofSeq (nr j)=sizeM (value cutStructure (a j) (tenv f hf)).val
   rw [cut_value]
   change _=sizeM (cutTerm (a j) (fun k=>ofRetained (f k) (hf k))).val
   rw [cutTerm_seq,sizeM_seq]
 have hs:Srep sr=canonicalInclusion.sImage (sEnv concreteBridge (tenv f hf) b):=by
   funext j
   change ofStrings (sr j)=bitsM (value cutStructure (b j) (tenv f hf)).val
   rw [cut_value]
   change _=bitsM (cutTerm (b j) (fun k=>ofRetained (f k) (hf k))).val
   rw [cutTerm_seq,bitsM_seq]
 rw [canonical_absoluteness,←hn,←hs,ATG.NonstandardStrings.bounded_los]
 change value cutStructure (test a b p) (tenv f hf)=value cutStructure one (tenv f hf)↔_
 rw [cut_value,cut_value]
 change cutTerm (test a b p) _=cutTerm one _ ↔ _
 rw [Subtype.ext_iff]
 change (cutTerm (test a b p) (fun k=>ofRetained (f k) (hf k))).val=(cutTerm one (fun k=>ofRetained (f k) (hf k))).val↔_
 rw [cutTerm_seq,cutTerm_seq,seq_eq]
 apply Filter.eventually_congr (Filter.Eventually.of_forall fun i=>?_ )
 change ATG.BinaryPVFormation.evalTerm (test a b p) (fun j=>f j i)=1↔_
 rw [test_exact,boolNum_true]
 rw [std_absoluteness]
 apply Iff.of_eq
 congr 1
 · funext j; exact congrArg Nat.size (standard_value _ _)
 · funext j; exact congrArg Nat.bits (standard_value _ _)

#print axioms test_cut_exact
end
end ATG.PaperIVLocal1082
