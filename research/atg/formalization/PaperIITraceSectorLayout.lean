import PaperIITraceSectorEmit
/-! Exact native wire-field meanings of the three physical scan modes. -/
namespace ATG.PaperII.TraceSectorLayout
open PaperI.Native TraceSectorEmit
open PCMSearchBuffer (buffer digit)

theorem singleton_flatMap {α β:Type} (f:α→β) (xs:List α):
    xs.flatMap (fun x=>[f x])=xs.map f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [ih]

theorem heads_bits (h n:Nat) (D:Nat→Nat) :
    sectorBits .heads h D n=oneHot n h := by
  unfold sectorBits bitsAt oneHot
  have he:∀ j:Nat,pairBits .heads (if j=h then 1 else 0) (D j)=[decide (j=h)]:=by
    intro j;by_cases hj:j=h <;> simp [pairBits,hj]
  simp only [he]
  exact singleton_flatMap _ _

theorem cells_bits (h n:Nat) (D:Nat→Nat) :
    sectorBits .cells h D n=(List.range n).flatMap (fun j=>beBits 2 (D j)):=by
  rfl

theorem out_bits (L:Nat) (o:Word) (ho:o.length≤L) :
    sectorBits .output o.length (fun j=>(buffer L o).getD j 0) (L+1)=
      o++List.replicate (L+1-o.length) false := by
  unfold sectorBits bitsAt pairBits
  have he:(List.range (L+1)).flatMap (fun j=>[((buffer L o).getD j 0)==2])=
      (List.range (L+1)).map (fun j=>((buffer L o).getD j 0)==2):=singleton_flatMap _ _
  rw [he]
  refine List.ext_getElem ?_ ?_
  · simp;omega
  · intro i hi hi'
    have hiL:i<L+1:=by simpa using hi
    simp only [List.getElem_map,List.getElem_range]
    by_cases h:i<o.length
    · rw [PCMSearchBuffer.buffer_data L o i h,List.getElem_append_left h]
      have hd:o.getD i false=o[i]:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
      rw [hd]
      cases hb:o[i] <;> simp [digit,hb]
    · rw [PCMSearchBuffer.buffer_zero L o i (by omega),List.getElem_append_right (by omega)]
      simp
#print axioms singleton_flatMap
#print axioms heads_bits
#print axioms cells_bits
#print axioms out_bits
end ATG.PaperII.TraceSectorLayout
