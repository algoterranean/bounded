import PaidUnary2458
import PaperIIPCMListCountFull
import PaperIIPCMIndexFull

/-! Actual historical packed-list count and lookup compiled into fixed
formed numerical terms. The outer numerical marker preserves raw
field trailing false bits. Binary index expansion is paid by the
physical packed-record length clock; correctness is asserted for
actual in-range indices, not arbitrary huge indices. -/
namespace ATG.PaperII.PackedList2458
open ATG.PaperII.WRepRepresented2458 ATG.PaperII.WRepWord2458
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordFields
open ATG.PaperII.PCMWordCompFull ATG.PaperII.PCMListCountFull
open ATG.PaperII.PCMIndexFull ATG.PaperII.ConePack
open ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVProof
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Count of the literal parsed ConePack list; malformed list fallback
is exactly zero, as in the actual native count machine. -/
theorem actual_packed_length_formed :
    ∃ t : Term 1, ∀ w : Word,
      evalTerm t (fun _=>markNum w)=((ConePack.decode w).getD []).length := by
  let f := fun w=>listLength (nth 0 w)
  have hf : WRep f := wordComp listLength (nth 0) count_rep (nth_rep 0)
  obtain ⟨t,ht⟩:=wrep_raw_tuple_formed (n:=1) f hf
  refine ⟨len (ms t one),fun w=>?_⟩
  have h:=ht (fun _=>w)
  change evalTerm t (fun _=>markNum w)=markNum (listLength (nth 0 (ConePack.encode [w]))) at h
  have hn : nth 0 (ConePack.encode [w])=w := by rw [nth_encode];rfl;simp
  rw [hn] at h
  change ((evalTerm t (fun _=>markNum w))/2).size=_
  rw [h,markClock]
  simp [listLength]

/-- Real native lookup with unary-index raw input and literal packed
record. It returns the full selected field, including trailing zeros. -/
theorem actual_unary_lookup_formed :
    ∃ t : Term 2, ∀ (u w : Word),
      evalTerm t ![markNum u,markNum w]=markNum (lookup (pairRaw u w)) := by
  let f := fun w=>lookup (pairRaw (nth 0 w) (nth 1 w))
  have hf : WRep f := wordComp lookup _ lookup_rep (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 1))
  obtain ⟨t,ht⟩:=wrep_raw_tuple_formed (n:=2) f hf
  refine ⟨t,fun u w=>?_⟩
  have h:=ht (![u,w]:Fin 2→Word)
  have h0 : nth 0 (ConePack.encode [u,w])=u := by rw [nth_encode];rfl;simp
  have h1 : nth 1 (ConePack.encode [u,w])=w := by rw [nth_encode];rfl;simp
  change evalTerm t (fun j=>markNum ((![u,w]:Fin 2→Word) j))=
      markNum (lookup (pairRaw (nth 0 (ConePack.encode [u,w])) (nth 1 (ConePack.encode [u,w])))) at h
  rw [h0,h1] at h
  have he : (fun j=>markNum ((![u,w]:Fin 2→Word) j))=![markNum u,markNum w] := by
    funext j; fin_cases j <;> rfl
  rwa [he] at h

/-- Bounded unary index: output consists of i true bits and an
additional numerical marker when i does not exceed the paid physical
input length clock. -/
def indexPresent : Code 3 := .compose (leT (succ (.var 0)) (.var 1))
def indexOne : Code 3 := .compose one

def indexUnary : Term 2 := markedTerm indexPresent indexOne (.var 1)

theorem indexPresent_exact (i x j : Nat) :
    evalCode indexPresent (push j ![i,x])=(if j < i then 1 else 0) := by
  change evalCode leCode (fun k=>evalTerm ((![succ (.var 0),.var 1]:Fin 2→Term 3) k)
    (push j ![i,x]))=_
  rw [eval_vec2,le_exact]
  rfl

theorem indexUnary_exact (i x : Nat) (hi : i≤x.size) :
    evalTerm indexUnary ![i,x]=markNum (List.replicate i true) := by
  rw [←G2444.mark_eq]
  apply marked_word_output
  · rw [←G2428.size_bits]
    simpa using hi
  · intro j hj
    rw [List.length_replicate] at hj
    rw [indexPresent_exact,if_pos hj]
    decide
  · intro j hj _
    rw [List.length_replicate] at hj
    rw [indexPresent_exact,if_neg (by exact Nat.not_lt.mpr hj)]
  · intro j hj
    rw [List.length_replicate] at hj
    change 1≠0↔(List.replicate i true)[j]?.getD false=true
    simp [hj]

/-- Exact formed bounded physical list lookup at a numeric index. -/
theorem actual_packed_lookup_formed :
    ∃ t : Term 2, ∀ (L : List Word) (i : Nat) (hi:i<L.length),
      evalTerm t ![i,markNum (ConePack.encode L)]=markNum L[i] := by
  obtain ⟨u,hu⟩:=actual_unary_lookup_formed
  let s : Sub 2 2 := ![indexUnary,.var 1]
  refine ⟨substTerm s u,fun L i hi=>?_⟩
  have hsize : i≤(markNum (ConePack.encode L)).size := by
    rw [←Nat.size_eq_bits_len,markNum_bits_exact]
    have he:=ConePack.encode_ge L
    simp [mark]
    omega
  rw [G2436.eval_subst]
  have hs : (fun j=>evalTerm (s j) ![i,markNum (ConePack.encode L)])=
      ![markNum (List.replicate i true),markNum (ConePack.encode L)] := by
    funext j
    fin_cases j
    · exact indexUnary_exact _ _ hsize
    · rfl
  rw [hs,hu,lookup_encoded]
  simp [hi]

/-- The exact decoded numerical field, if a caller needs the historical
raw field numeric value rather than its outer-marker representation. -/
theorem actual_packed_lookup_decoded_formed :
    ∃ t : Term 2, ∀ (L : List Word) (i : Nat) (hi:i<L.length),
      evalTerm t ![i,markNum (ConePack.encode L)]=decodeBits L[i] := by
  obtain ⟨t,ht⟩:=actual_packed_lookup_formed
  exact ⟨unmarkTerm t,fun L i hi=>unmarkTerm_exact t _ _ (ht L i hi)⟩

#print axioms actual_packed_length_formed
#print axioms actual_unary_lookup_formed
#print axioms indexUnary_exact
#print axioms actual_packed_lookup_formed
#print axioms actual_packed_lookup_decoded_formed
end
end ATG.PaperII.PackedList2458
