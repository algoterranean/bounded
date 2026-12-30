import BufferedNative2471
import PaperIConventionalNativeRead

/-! The old ordinary prepared six-track columns carry precisely the
buffered raw search output on track 3. This is true for arbitrary
allocated capacity, not just the length of the output. -/
namespace ATG.PaperII.SearchShadow2463
open PaperI.Native
open PaperI.ConventionalTrack
noncomputable section
set_option maxHeartbeats 1500000

def digitBits (n:Nat):Bits:=if n=1 then [false] else if n=2 then [true] else []

theorem out_cell_exact2471 (T:Nat)(out:Bits)(i:Nat):
    digitBits ((outCells T out).getD i 0) =
      if i<out.length then [out.getD i false] else [] :=by
  by_cases h:i<out.length
  · rw [if_pos h]
    unfold outCells
    rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
    cases out[i] <;> rfl
  · rw [if_neg h]
    unfold outCells
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map,List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> rfl

theorem out_cell_bound2471 (T:Nat)(out:Bits)(i:Nat):
    (outCells T out).getD i 0<4 :=by
  by_cases h:i<out.length
  · unfold outCells
    rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
    cases out[i] <;> decide
  · unfold outCells
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map,List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> decide

theorem indexed_output2471 (T N:Nat)(out:Bits):
    (List.range N).flatMap (fun i=>digitBits ((outCells T out).getD i 0))=out.take N:=by
  induction N with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,out_cell_exact2471]
    by_cases h:n<out.length
    · rw [if_pos h,List.take_succ_eq_append_getElem h]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    · rw [if_neg h,List.append_nil]
      rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]

theorem column_output2471 (F:Bits)(c:Config)(T i:Nat):
    digitBits ((nativeColumn F (shadowConfig T c) i 3).value.val) =
      digitBits ((outCells T c.output).getD i 0) :=by
  change digitBits (((outCells T c.output).getD i 0)%4)=_
  rw [Nat.mod_eq_of_lt (out_cell_bound2471 _ _ _)]

/-- Flattening physical track-three payload trits exactly yields the
entire marked output, because all remaining allocation is blank. -/
theorem grid_output2471 (F:Bits)(c:Config)(T H:Nat)(h:c.output.length≤H+1):
    (nativeGrid F (shadowConfig T c) H).flatMap (fun col=>digitBits (col 3).value.val)=c.output:=by
  unfold nativeGrid
  rw [List.flatMap_map]
  have he:(fun i=>digitBits ((nativeColumn F (shadowConfig T c) i 3).value.val)) =
      (fun i=>digitBits ((outCells T c.output).getD i 0)):=funext (column_output2471 F c T)
  rw [he,indexed_output2471,List.take_of_length_le h]

#print axioms out_cell_exact2471
#print axioms indexed_output2471
#print axioms grid_output2471
end
end ATG.PaperII.SearchShadow2463
