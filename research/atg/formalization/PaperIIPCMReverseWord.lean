import PaperIIPCMPermitTableAlgebra
import PaperIIPCMTraceDimArithmetic
import PaperIIPCMConditionalWord
set_option maxHeartbeats 250000
namespace ATG.PaperII.PCMRankWord
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal
open PCMRecordHeadStep PCMRecordSlices PCMPermitTableAlgebra PCMTraceDims PCMConditionalWord PCMEnum

/-- Raw native bit reading at the reverse position. Input pair (index,data).
The offset is the actual remaining suffix length after dropping i+1. -/
def indexPlus (w:Word):Word:=left w++[true]
theorem indexPlus_rep:WRep indexPlus:=
  ProducerClockFields.append_rep left (fun _=>[true]) PCMLeft.left_rep (ProducerBasic.const_rep [true])
def reverseOffset:Word→Word:=dropBy indexPlus right
theorem reverseOffset_rep:WRep reverseOffset:=dropBy_rep indexPlus right indexPlus_rep PCMRight.right_rep
def reverseBit (w:Word):Bool:=eqConst [true] (takeBy (fun _=>[true]) (dropBy reverseOffset right) w)
theorem reverseBit_rep:BRep reverseBit:=
  PCMBooleanComp.boolComp (eqConst [true]) (takeBy (fun _=>[true]) (dropBy reverseOffset right)) (eqConst_rep [true])
    (takeBy_rep (fun _=>[true]) (dropBy reverseOffset right) (ProducerBasic.const_rep [true]) (dropBy_rep reverseOffset right reverseOffset_rep PCMRight.right_rep))

theorem reverseBit_exact (x:Word) (i:Nat) (hi:i<x.length):
    reverseBit (pairRaw (List.replicate i true) x)=x[x.length-1-i] := by
  let w:=pairRaw (List.replicate i true) x
  have hr:right w=x:=right_pair _ _
  have hl:left w=List.replicate i true:=left_pair _ _
  have hn:(indexPlus w).length=i+1:=by simp [indexPlus,hl]
  have hO:(reverseOffset w).length=x.length-(i+1):=by
    rw [reverseOffset,dropBy_exact indexPlus right w (by rw [hn,hr];omega),List.length_drop,hr,hn]
  have hlen:(reverseOffset w).length≤(right w).length:=by rw [hO,hr];omega
  have ht:((fun _ : Word=>[true]) w).length≤(dropBy reverseOffset right w).length:=by
    rw [dropBy_exact reverseOffset right w hlen,List.length_drop,hr,hO]
    change 1≤x.length-(x.length-(i+1));omega
  change reverseBit w=_
  unfold reverseBit
  rw [takeBy_exact (fun _=>[true]) (dropBy reverseOffset right) w ht,dropBy_exact reverseOffset right w hlen,hr,hO]
  have hx:x.length-(i+1)<x.length:=by omega
  have he:(x.drop (x.length-(i+1))).take 1=[x[x.length-(i+1)]]:=by
    exact List.take_one_drop_eq_of_lt_length hx
  change eqConst [true] ((x.drop (x.length-(i+1))).take 1)=x[x.length-1-i]
  rw [he]
  simp [eqConst,show x.length-(i+1)=x.length-1-i by omega]

def reverseWord (x:Word):Word:=if eqConst [] x then [] else maskOf reverseBit predWord id x
theorem reverseWord_rep (K:PTable):WRep reverseWord:=
  ifWord_rep (eqConst []) (fun _=>[]) (maskOf reverseBit predWord id)
    (eqConst_rep []) (ProducerBasic.const_rep []) (maskOf_rep K _ _ _ reverseBit_rep predWord_rep PCMIdentity.identity_rep)

theorem reverseWord_exact (x:Word):reverseWord x=x.reverse:=by
  cases x with
  | nil=>rfl
  | cons b x=>
    let w:=b::x
    change reverseWord w=w.reverse
    have hpos:0<w.length:=by simp [w]
    have hl:(predWord w).length=w.length-1:=by rw [predWord_tail];simp [w]
    unfold reverseWord
    have hn:eqConst [] w=false:=by simp [eqConst,w]
    rw [hn]
    simp only [Bool.false_eq_true,ite_false,maskOf_exact,id_eq,hl,show w.length-1+1=w.length by omega]
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have h:i<w.length:=by simpa using hi
      rw [List.getElem_map,List.getElem_range]
      exact (reverseBit_exact w i h).trans (List.getElem_reverse (l:=w) (i:=i) hi').symm


#print axioms indexPlus_rep
#print axioms reverseOffset_rep
#print axioms reverseBit_rep
#print axioms reverseBit_exact
#print axioms reverseWord_rep
#print axioms reverseWord_exact
end ATG.PaperII.PCMRankWord
