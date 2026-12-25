import PaperISparseReferenceTwin1074
import PaperISparseFrontExact1074
import PaperISparseCandidateQuery1074

/-! Actual ordinary fixed-degree native reference for precisely Rev941
sparse diagonal language D_s. Off-domain words reject; on-domain words
use the actual enumerated literal code, exact positive coefficient, and
inclusive supplied clock. No supplied result bit or interpreter oracle. -/
namespace PaperI.SparseReference1074
open PaperI.Native SparseEnumeration1072 SparseReferenceTwin1074
open ATG.PaperII PCMKernelClosure
noncomputable section
set_option maxHeartbeats 600000

def finalGate (s:Nat)(g:Word→Bool)(F:Word):Bool :=
  distinguished F && !(g (SparseCandidateQuery1074.query s F))

theorem finalGate_rep (s:Nat)(g:Word→Bool)(hg:BRep g):BRep (finalGate s g):=
  PCMConjunctionFull.conjunction _ _ SparseFrontExact1074.distinguished_rep
    (PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp _ _ hg (SparseCandidateQuery1074.query_rep s)))

theorem finalGate_exact (s:Nat)(g:Word→Bool)
    (hg:∀ E F t,g (SparseAccept1073.input E F t)=yes E F t)(F:Word):
    finalGate s g F=D s F :=by
  unfold finalGate D
  cases hd:distinguished F with
  | false=>simp
  | true=>
    rw [SparseCandidateQuery1074.query_exact s F hd,hg]
    simp

theorem sparse_decision_rep (s:Nat):BRep (D s) :=by
  obtain ⟨g,hg,he⟩:=SparseAccept1073.native_accept
  have h:=finalGate_rep s g hg
  rw [show finalGate s g=D s from funext (finalGate_exact s g he)] at h
  exact h

/-- Actual always-terminal literal original 36-row reference, for every
separately fixed ordinary s, with one fixed inclusive polynomial clock. -/
theorem native_sparse_reference (s:Nat):NativeReference (D s):=
  native_reference _ (sparse_decision_rep s)

#print axioms finalGate_rep
#print axioms finalGate_exact
#print axioms sparse_decision_rep
#print axioms native_sparse_reference
end
end PaperI.SparseReference1074
