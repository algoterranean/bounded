import PaperIIPCMCodeShapeRepExtra
import PaperIIPCMCodeRowsExact
import PaperIIPCMCodeRowsRep
import PaperIIPCMPermitTableAlgebra
/-! Exact ordinary code validation via native marker/header/length and
the universal finite table over genuine indexed row legality. The only
remaining representability ingredient for this module is the actual
fixed-width binary cap q+1, treated separately from code validity. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMCodeParse
open PaperI.Native PCMKernelClosure PCMRecordHeadStep PCMRecordCodeRow
open PCMPermitTableAlgebra PCMCodeShape PCMCodeRows

def cap (E:Word):Word:=beBits (width (qWord E).length) ((qWord E).length+1)
def rowValid (k:Kind) (w:Word):Bool:=codeRowCheck k (pairRaw (cap (right w)) (rowRecord k w))
def rowBound (k:Kind) (E:Word):Word:=predWord (rowsW k E)
def valid (k:Kind) (E:Word):Bool:=Bool.and (shape k E) (allOf (rowValid k) (rowBound k) id E)

theorem rowBound_rep (k:Kind):WRep (rowBound k):=
  PCMWordCompFull.wordComp predWord (rowsW k) predWord_rep (rowsW_rep k)

theorem rowValid_rep (hcap:WRep cap) (k:Kind):BRep (rowValid k):=
  PCMBooleanComp.boolComp (codeRowCheck k) (fun w=>pairRaw (cap (right w)) (rowRecord k w)) (codeRowCheck_rep k)
    (PCMPairFull.pair (fun w=>cap (right w)) (rowRecord k)
      (PCMWordCompFull.wordComp cap right hcap PCMRight.right_rep) (rowRecord_rep k))

theorem valid_rep (K:PTable) (hcap:WRep cap) (k:Kind):BRep (valid k):=
  PCMConjunctionFull.conjunction (shape k) (allOf (rowValid k) (rowBound k) id) (shape_rep k)
    (allOf_rep K _ _ _ (rowValid_rep hcap k) (rowBound_rep k) PCMIdentity.identity_rep)

theorem rowValid_exact (k:Kind) (q:Nat) (D:Word) (i:Nat)
    (h:q≤D.length) (hD:D.length=q*scans k*rowWidth k q) (hi:i<q*scans k):
    rowValid k (input q D i)=true↔rowOK k q (rowFrom k q D i)=true := by
  unfold rowValid input
  rw [right_pair,cap,qWord_literal _ _ h,List.length_replicate]
  exact record_legality k q D i h hD hi

theorem valid_literal (k:Kind) (q:Nat) (D:Word)
    (hq:0<q) (hD:D.length=q*scans k*rowWidth k q):
    valid k (mark (List.replicate q true++[false]++D))=true ↔
      ∀ i<q*scans k,rowOK k q (rowFrom k q D i)=true := by
  let E:=mark (List.replicate q true++[false]++D)
  have hs:shape k E=true:=(shape_exact k E).mpr ⟨q,D,rfl,hq,hD⟩
  have hsc:0<scans k:=by cases k <;> decide
  have hrw:0<rowWidth k q:=by unfold rowWidth width;omega
  have hCap:q≤D.length:=by
    rw [hD];exact (Nat.le_mul_of_pos_right q hsc).trans (Nat.le_mul_of_pos_right _ hrw)
  have hQ:qWord E=List.replicate q true:=qWord_literal q D hCap
  have hRows:=(dimensions k E).2.2.1
  rw [hQ,List.length_replicate] at hRows
  have hBound:(rowBound k E).length=q*scans k-1:=by
    unfold rowBound
    rw [predWord_tail,List.length_tail,hRows]
  have hN:0<q*scans k:=Nat.mul_pos hq hsc
  change valid k E=true↔_
  unfold valid
  rw [Bool.and_eq_true,hs]
  simp only [true_and,allOf_exact,hBound,id_eq]
  constructor
  · intro h i hi
    exact (rowValid_exact k q D i hCap hD hi).mp (h i (by omega))
  · intro h i hi
    have hI:i<q*scans k:=by omega
    exact (rowValid_exact k q D i hCap hD hI).mpr (h i hI)

theorem parse_iff (k:Kind) (E:Word):
    valid k E=true↔∃ C,parseMarked k E=some C := by
  constructor
  · intro h
    have hs:shape k E=true:=by unfold valid at h;rw [Bool.and_eq_true] at h;exact h.1
    obtain ⟨q,D,hE,hq,hD⟩:=(shape_exact k E).mp hs
    rw [hE] at h
    have hall:=(valid_literal k q D hq hD).mp h
    let C:Code:=⟨q,bodyRows k q D⟩
    refine ⟨C,?_⟩
    rw [hE,parseMarked,unmark_mark]
    change parseRaw k (List.replicate q true++[false]++D)=some C
    apply parseRaw_exact.mpr
    refine ⟨D,by simp [C,List.append_assoc],hq,hD,rfl,?_⟩
    intro r hr
    change r∈bodyRows k q D at hr
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
    exact hall i (List.mem_range.mp hi)
  · rintro ⟨C,hC⟩
    obtain ⟨D,hE,hq,hD,hr,hall⟩:=parseMarked_exact hC
    rw [hE]
    rw [show List.replicate C.q true++false::D=List.replicate C.q true++[false]++D by simp [List.append_assoc]]
    apply (valid_literal k C.q D hq hD).mpr
    intro i hi
    apply hall
    rw [hr]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
#print axioms rowBound_rep
#print axioms rowValid_rep
#print axioms valid_rep
#print axioms rowValid_exact
#print axioms valid_literal
#print axioms parse_iff
end ATG.PaperII.PCMCodeParse
