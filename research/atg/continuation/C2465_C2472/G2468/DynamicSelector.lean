import ActualCoverage
import PaperIISourceNativeBounded
import PaperIIPCMIndexFull
import PaperIIPCMListCountFull

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443
open PCMKernelClosure PCMRecordCompose PCMRecordFields PCMRecordLocal PCMRecordHeadStep
open PCMIndexFull
open SourceNativeBounded (boundedLeast boundedLeast_rep boundedMask_exact)
open PaperI.Native ConePack
set_option maxHeartbeats 500000

def input (m : Nat) (F G H : Word) : Word := encode [sourceSeed m,F,G,H]

theorem inputFields (m : Nat) (F G H : Word) :
    nth 0 (input m F G H)=sourceSeed m ∧ nth 1 (input m F G H)=F ∧
    nth 2 (input m F G H)=G ∧ nth 3 (input m F G H)=H :=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

def ctx (w : Word) : Word := pairRaw (rowsDefault (nth 3 w)) (nth 1 w)

theorem ctx_rep : WRep ctx :=
  PCMPairFull.pair _ _
    (PCMWordCompFull.wordComp rowsDefault (nth 3) rowsDefault_rep (nth_rep 3)) (nth_rep 1)

def cap (w : Word) : Word := PCMListCountFull.listLength (rowsDefault (nth 3 w))
theorem cap_rep : WRep cap :=
  PCMWordCompFull.wordComp PCMListCountFull.listLength (fun w=>rowsDefault (nth 3 w))
    PCMListCountFull.count_rep (PCMWordCompFull.wordComp rowsDefault (nth 3) rowsDefault_rep (nth_rep 3))

def atRow (w : Word) : Word := lookup (pairRaw (left w) (left (right w)))
theorem atRow_rep : WRep atRow :=
  PCMWordCompFull.wordComp lookup (fun w=>pairRaw (left w) (left (right w))) lookup_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep
      (PCMWordCompFull.wordComp left right PCMLeft.left_rep PCMRight.right_rep))

def matchAt (w : Word) : Bool := eqW (fun w=>nth 0 (atRow w)) (fun w=>right (right w)) w
theorem matchAt_rep : BRep matchAt :=
  eqW_rep _ _ (PCMWordCompFull.wordComp (nth 0) atRow (nth_rep 0) atRow_rep)
    (PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep)

def firstIndex (w : Word) : Word := boundedLeast matchAt cap ctx w
theorem firstIndex_rep : WRep firstIndex := boundedLeast_rep _ _ _ matchAt_rep cap_rep ctx_rep

def selected (w : Word) : Word := atRow (pairRaw (firstIndex w) (ctx w))
theorem selected_rep : WRep selected :=
  PCMWordCompFull.wordComp atRow (fun w=>pairRaw (firstIndex w) (ctx w)) atRow_rep
    (PCMPairFull.pair _ _ firstIndex_rep ctx_rep)

theorem ctx_exact (m : Nat) (F G H : Word) :
    ctx (input m F G H)=pairRaw (encode ((packOf H).rows.map rowEncode)) F := by
  unfold ctx
  rw [(inputFields m F G H).2.2.2,(inputFields m F G H).2.1,rowsDefault_exact]

theorem cap_exact (m : Nat) (F G H : Word) :
    (cap (input m F G H)).length=(packOf H).rows.length := by
  unfold cap
  rw [(inputFields m F G H).2.2.2,rowsDefault_exact]
  simp [PCMListCountFull.listLength,decode_complete]

theorem rowAt_exact (p : Pack) (F : Word) (i : Nat) (hi : i<p.rows.length) :
    atRow (pairRaw (List.replicate i true) (pairRaw (encode (p.rows.map rowEncode)) F))=
      rowEncode p.rows[i] := by
  rw [atRow,left_pair,right_pair,left_pair,lookup_encoded]
  simp [hi]

theorem matchAt_exact (p : Pack) (F : Word) (i : Nat) (hi : i < p.rows.length) :
    matchAt (pairRaw (List.replicate i true) (pairRaw (encode (p.rows.map rowEncode)) F))=
      (p.rows[i].raw==F) := by
  unfold matchAt eqW eqPair
  simp only [left_pair,right_pair]
  rw [rowAt_exact _ _ _ hi]
  unfold rowEncode
  rw [nth_encode _ _ (by simp)]
  rfl

theorem firstIndex_exact (m : Nat) (F G H : Word) :
    (firstIndex (input m F G H)).length =
      (packOf H).rows.findIdx (fun row=>row.raw==F) := by
  unfold firstIndex SourceNativeBounded.boundedLeast
  rw [List.length_replicate,boundedMask_exact,cap_exact,ctx_exact]
  let p:=packOf H
  have he : (List.range p.rows.length).map (fun i=>matchAt (pairRaw (List.replicate i true)
      (pairRaw (encode (p.rows.map rowEncode)) F))) =
      p.rows.map (fun row=>row.raw==F) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact matchAt_exact _ _ _ (by simpa using hi)
  change ((List.range p.rows.length).map _).findIdx id = _
  rw [he]
  simp
  rfl


theorem findIdx_getElem_option {α : Type} (p : α→Bool) (L : List α) :
    L[L.findIdx p]? = L.find? p := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    cases h:p a <;> simp [List.findIdx_cons,List.find?,h,ih]

theorem selected_exact (m : Nat) (F G H : Word) :
    selected (input m F G H) =
      (((packOf H).rows.find? (fun row=>row.raw==F)).map rowEncode).getD [] := by
  let p:=packOf H
  let k:=p.rows.findIdx (fun row=>row.raw==F)
  unfold selected atRow
  rw [left_pair,right_pair,ctx_exact,left_pair,lookup_encoded,firstIndex_exact]
  change ((p.rows.map rowEncode)[k]?).getD [] = _
  rw [List.getElem?_map]
  exact congrArg (fun x=> (x.map rowEncode).getD []) (findIdx_getElem_option _ _)

#print axioms inputFields
#print axioms ctx_rep
#print axioms cap_rep
#print axioms atRow_rep
#print axioms matchAt_rep
#print axioms firstIndex_rep
#print axioms selected_rep
#print axioms firstIndex_exact
#print axioms selected_exact
end ATG.PaperII.BatchDynamic2468
