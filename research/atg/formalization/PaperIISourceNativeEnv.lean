import PaperIIPCMRecordCompose
import PaperIISourceReducedClosure
set_option maxHeartbeats 500000
namespace ATG.PaperII.SourceNativeEnv
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes
noncomputable section
def encodeCar : (s:Ty)→Car s→Word
  | .num,n=>List.replicate n true
  | .str,w=>w.val
def encodeEnv {k:Nat}{arg:Fin k→Ty}(a:Env arg):Word :=
  encode (List.ofFn fun j=>encodeCar (arg j) (a j))
def UniformOp {k:Nat}{arg:Fin k→Ty}{s:Ty}(f:Op k arg s):Prop :=
  ∃ h:Word→Word,WRep h ∧ ∀ a, h (encodeEnv a)=encodeCar s (f.run a)
theorem projection {k:Nat}{arg:Fin k→Ty}(a:Env arg)(j:Fin k):
    nth j.val (encodeEnv a)=encodeCar (arg j) (a j):=by
  unfold encodeEnv
  rw [nth_encode _ _ (by simpa using j.isLt)]
  simp [List.getD_eq_getElem?_getD,j.isLt]

def extendRaw (w:Word):Word:=mark (pairRaw (left w) (right w))
theorem extendRaw_rep:WRep extendRaw:=
  PCMWordCompFull.wordComp mark (fun w=>pairRaw (left w) (right w)) PCMMarker.marker_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep PCMRight.right_rep)
theorem extend_raw_exact {k:Nat}{arg:Fin k→Ty}(a:Env arg)(i:Nat):
    extendRaw (pairRaw (List.replicate i true) (encodeEnv a))=encodeEnv (extend i a):=by
  simp only [extendRaw,left_pair,right_pair,mark_pairRaw,encodeEnv,List.ofFn_succ,extend,encodeCar]
  rfl

#print axioms projection
#print axioms extendRaw_rep
#print axioms extend_raw_exact
end
end ATG.PaperII.SourceNativeEnv
