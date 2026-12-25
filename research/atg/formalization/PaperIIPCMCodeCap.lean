import PaperIIPCMCodeParse
import PaperIIPCMRankWord
/-! Actual canonical binary cap q+1 from the physical code header.
The old ordinal encoder produces least-significant digits; native
reverse plus the leading true produces the precise big-endian width.
This removes the separate cap-representability assumption from the
complete literal code validity predicate. -/
set_option maxHeartbeats 350000
namespace ATG.PaperII.PCMCodeCap
open PaperI.Native PCMKernelClosure PCMPermitTableAlgebra PCMTraceDims PCMEnum
open PCMCodeShape PCMCodeParse PCMRankWord

def ordinal (E:Word):Word:=wordAt (qWord E).length
def capCandidate (E:Word):Word:=[true]++reverseWord (ordinal E)

theorem ordinal_rep:WRep ordinal:=
  PCMWordCompFull.wordComp (fun w=>wordAt w.length) qWord PCMOrdinalFull.wordAt_rep qWord_rep

theorem candidate_rep (K:PTable):WRep capCandidate:=
  ProducerClockFields.append_rep (fun _=>[true]) (fun E=>reverseWord (ordinal E))
    (ProducerBasic.const_rep [true]) (PCMWordCompFull.wordComp reverseWord ordinal (reverseWord_rep K) ordinal_rep)

theorem candidate_exact (E:Word):capCandidate E=cap E := by
  let q:=(qWord E).length
  change [true]++reverseWord (wordAt q)=beBits (width q) (q+1)
  rw [reverseWord_exact]
  have hl:(true::(wordAt q).reverse).length=width q:=by
    simpa using ordinal_width q
  have hv:beValue (true::(wordAt q).reverse)=q+1:=by
    rw [ordinal_binary,wordAt_inverse]
  change true::(wordAt q).reverse=beBits (width q) (q+1)
  apply value_injective_equal_width
  · rw [beBits_length]
    exact hl
  · rw [beBits_value _ _ (width_bound q)]
    exact hv

theorem cap_rep (K:PTable):WRep cap := by
  have h:=candidate_rep K
  have he:capCandidate=cap:=funext candidate_exact
  rwa [he] at h

theorem valid_rep (K:PTable) (k:Kind):BRep (PCMCodeParse.valid k):=
  PCMCodeParse.valid_rep K (cap_rep K) k

theorem parseFlag_eq (k:Kind) (E:Word):
    PCMCodeParse.valid k E=(parseMarked k E).isSome := by
  cases h:parseMarked k E with
  | none =>
    have hn:¬PCMCodeParse.valid k E=true:=by
      intro ht
      obtain ⟨C,hC⟩:=(PCMCodeParse.parse_iff k E).mp ht
      rw [h] at hC
      contradiction
    simp [Bool.eq_false_iff.mpr hn]
  | some C =>
    have ht:PCMCodeParse.valid k E=true:=(PCMCodeParse.parse_iff k E).mpr ⟨C,h⟩
    simp [ht]

theorem parseFlag_rep (K:PTable) (k:Kind):BRep (fun E=>(parseMarked k E).isSome) := by
  have h:=valid_rep K k
  have he:PCMCodeParse.valid k=(fun E=>(parseMarked k E).isSome):=funext (parseFlag_eq k)
  rwa [he] at h

#print axioms ordinal_rep
#print axioms candidate_rep
#print axioms candidate_exact
#print axioms cap_rep
#print axioms valid_rep
#print axioms parseFlag_eq
#print axioms parseFlag_rep
end ATG.PaperII.PCMCodeCap
