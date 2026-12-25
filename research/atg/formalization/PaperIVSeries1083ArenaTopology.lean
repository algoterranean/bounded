import PaperIVSeries1083ArenaBounds
import PaperIVSeries1083ArenaArithmetic

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unnecessarySimpa false

theorem flat_rect {α β : Type}(xs:List α)(f:α→List β)(w:Nat)
 (h:∀ a∈xs,(f a).length=w)(i j:Nat)(hi:i<xs.length)(hj:j<w)
 (d:α)(e:β):
 (xs.flatMap f).getD (i*w+j) e=(f (xs.getD i d)).getD j e:=by
 induction xs generalizing i with
 | nil=>simp at hi
 | cons a xs ih=>
   have ha:=h a (List.mem_cons_self ..)
   have htail : ∀ x∈xs,(f x).length=w:=fun x hx=>h x (List.mem_cons_of_mem _ hx)
   cases i with
   | zero=>
     simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getD_cons_zero]
     rw [List.getD_append _ _ _ _ (by rw [ha];exact hj)]
   | succ i=>
     simp only [List.flatMap_cons,List.getD_cons_succ]
     rw [Nat.succ_mul,show i*w+w+j=w+(i*w+j) by omega,
       List.getD_append_right _ _ _ _ (by rw [ha];omega),ha,Nat.add_sub_cancel_left]
     exact ih htail i (by simpa using hi)

theorem stage_gate_exact (l n i j:Nat)(hi:i<(checkerWitness n).length)(hj:j<gateStride l):
 (refGates l n).getD (stageGateBase l i+j) default=(stageGates l i).getD j default:=by
 unfold refGates stageGateBase
 rw [show 2+i*gateStride l+j=2+(i*gateStride l+j) by omega,
    List.getD_append_right _ _ _ _ (by simp)]
 simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_sub_cancel_left]
 rw [flat_rect _ _ _ (fun a _=>stageGates_length l a) i j (by simpa using hi) hj 0 default]
 rw [show (List.range (checkerWitness n).length).getD i 0=i by
   rw [List.getD_eq_getElem?_getD,List.getElem?_range hi,Option.getD_some]]

theorem gate_primary_read (l n r j:Nat)(hr:r<primaryCount l (checkerWitness n).length)
 (hj:j≤2*refK l):
 readRow (2*refK l) r (packedReference l n) j=((refPrimary l n).getD r 0).testBit j:=by
 exact field_read _ _ _ _ _ (by rw [refPrimary_length];exact hr) hj
theorem gate_primary_value (l n r:Nat)(hn:n<2^l)
 (hr:r<primaryCount l (checkerWitness n).length):
 value (2*refK l) (readRow (2*refK l) r (packedReference l n))=(refPrimary l n).getD r 0:=by
 have hh:r<(refPrimary l n).length:=by rwa [refPrimary_length]
 have hmem:(refPrimary l n).getD r 0∈refPrimary l n:=by
   simpa [List.getD,List.getElem?_eq_getElem,hh] using List.getElem_mem hh
 have hb:=ref_primary_bounded l n hn _ hmem
 exact field_value _ _ _ _ hh (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem gate_primary_small (l n r:Nat)(hn:n<2^l)
 (hr:r<primaryCount l (checkerWitness n).length):
 value (2*refK l) (readRow (2*refK l) r (packedReference l n))<2^refK l:=by
 rw [gate_primary_value _ _ _ hn hr]
 apply ref_primary_bounded _ _ hn
 have hh:r<(refPrimary l n).length:=by rwa [refPrimary_length]
 simpa [List.getD,List.getElem?_eq_getElem,hh] using List.getElem_mem hh

theorem ref_gate_base_exact (l n j:Nat):
 gateBase (refK l) (refPrimary l n).length j=primaryCount l (checkerWitness n).length+
 j*(3*refK l+3):=by rw [gateBase,refPrimary_length,gateRows]

#print axioms flat_rect
#print axioms stage_gate_exact
#print axioms gate_primary_read
#print axioms gate_primary_value
#print axioms gate_primary_small
#print axioms ref_gate_base_exact
end
end ATG.PaperIVSeries1083
