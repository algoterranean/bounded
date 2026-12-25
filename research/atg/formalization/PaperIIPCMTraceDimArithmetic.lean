import PaperIIPCMClockIndexed
import PaperIIPCMOrdinalFull
import PaperIIPCMRecordCompose
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTraceDims
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMRecordSlices PCMRecordLengthOrder PCMUnaryProduct PCMEnum

def unaryOf (f:Word→Word) (w:Word):Word:=List.replicate (f w).length true
theorem unaryOf_rep (f:Word→Word) (hf:WRep f):WRep (unaryOf f):=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) f ProducerBasic.unary_rep hf

def addWord (f g:Word→Word) (w:Word):Word:=unaryOf f w++unaryOf g w
theorem addWord_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):WRep (addWord f g):=
  ProducerClockFields.append_rep (unaryOf f) (unaryOf g) (unaryOf_rep f hf) (unaryOf_rep g hg)
theorem addWord_len (f g:Word→Word) (w:Word):(addWord f g w).length=(f w).length+(g w).length:=by
  simp [addWord,unaryOf]

def mulWord (f g:Word→Word) (w:Word):Word:=unaryProduct (unaryOf f w++[false]++unaryOf g w)
theorem mulWord_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):WRep (mulWord f g):=
  PCMWordCompFull.wordComp unaryProduct (fun w=>unaryOf f w++[false]++unaryOf g w) unaryProduct_rep
    (ProducerClockFields.append_rep (fun w=>unaryOf f w++[false]) (unaryOf g)
      (ProducerClockFields.append_rep (unaryOf f) (fun _=>[false]) (unaryOf_rep f hf) (ProducerBasic.const_rep [false])) (unaryOf_rep g hg))
theorem mulWord_len (f g:Word→Word) (w:Word):(mulWord f g w).length=(f w).length*(g w).length:=by
  unfold mulWord unaryOf unaryProduct
  rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
  simp

theorem ordinal_upper (w:Word):wordCode w+2≤2^(w.length+1):=by
  induction w with
  | nil=>decide
  | cons b w ih=>cases b <;> simp [wordCode,Nat.pow_succ] at * <;> omega
theorem ordinal_lower (w:Word):2^w.length≤wordCode w+1:=by
  induction w with
  | nil=>decide
  | cons b w ih=>cases b <;> simp [wordCode,Nat.pow_succ] at * <;> omega
theorem ordinal_width (q:Nat):(wordAt q).length+1=width q:=by
  have hlo:2^(wordAt q).length≤q+1:=by simpa [wordAt_inverse] using ordinal_lower (wordAt q)
  have hhi:q+1<2^((wordAt q).length+1):=by
    have h:=ordinal_upper (wordAt q)
    rw [wordAt_inverse] at h
    omega
  have h: (q+1).log2=(wordAt q).length := (Nat.log2_eq_iff (by omega : q+1≠0)).mpr ⟨hlo,hhi⟩
  simp [width,h]


#print axioms unaryOf_rep
#print axioms addWord_rep
#print axioms addWord_len
#print axioms mulWord_rep
#print axioms mulWord_len
#print axioms ordinal_upper
#print axioms ordinal_lower
#print axioms ordinal_width
end ATG.PaperII.PCMTraceDims
