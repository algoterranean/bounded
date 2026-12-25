import PNP.TM.MarkedFieldCopy

/-! Reflection interfaces for marked, mixed-content fields. The reversal is
only a description of the reflected physical tape; no encoded word is moved
or reversed by an extra machine operation. -/
namespace PNP.TM.MarkedFieldMirror

open MarkedFieldOutput FixedFrameScan

def fields (xs : List (List Symbol)) := xs.reverse.map List.reverse

theorem fields_cons (x : List Symbol) (xs : List (List Symbol)) :
    fields (x::xs) = fields xs++[x.reverse] := by simp only [fields,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]

theorem fields_append (xs ys : List (List Symbol)) : fields (xs++ys) = fields ys++fields xs := by
  simp only [fields,List.reverse_append,List.map_append]

theorem fields_unary (xs : List Nat) : fields (unary xs) = unary xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change fields (List.replicate x .one::unary xs) = _
    rw [fields_cons,ih,List.reverse_replicate,List.reverse_cons,unary_append]
    rfl

theorem fields_twice (xs : List (List Symbol)) : fields (fields xs) = xs := by
  simp only [fields,← List.map_reverse,List.map_map,List.reverse_reverse]
  have h : (fun x : List Symbol => x.reverse.reverse) = id := by funext x; exact List.reverse_reverse x
  simp only [Function.comp_def,h,List.map_id]

theorem fields_length (xs : List (List Symbol)) : (fields xs).length = xs.length := by
  simp only [fields,List.length_map,List.length_reverse]

theorem data_fields (xs : List (List Symbol)) (left : List Symbol) : data (fields xs) left = frame xs left := by
  induction xs generalizing left with
  | nil => rfl
  | cons x xs ih => simp only [fields_cons,data_append,data,ih,frame]

theorem frame_fields (xs : List (List Symbol)) (left : List Symbol) : frame (fields xs) left = data xs left := by
  have h := data_fields (fields xs) left
  rw [fields_twice] at h
  exact h.symm

theorem clean (xs : List (List Symbol)) (h : Clean xs) : Clean (fields xs) := by
  intro f hf s hs
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact h g (List.mem_reverse.mp hg) s (List.mem_reverse.mp hs)

theorem volume_fields (xs : List (List Symbol)) : volume (fields xs) = volume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fields_cons,volume_append,volume_cons,List.length_reverse,ih,show volume [] = 0 by rfl]; omega

/-- The source anchor at the right end of the original bank is the left
anchor of the reflected bank. Both exterior frames retain their zipper order. -/
theorem outer_tape (xs : List (List Symbol)) (left right : List Symbol) :
    TapeMirror.tape (FramedSourceLoop.marked right (frame xs left)) = tape (fields xs) left right := by
  simp only [tape,FramedSourceLoop.marked,SegmentScan.fromRight,TapeMirror.tape,data_fields]

theorem inner_tape (xs : List (List Symbol)) (left right : List Symbol) :
    TapeMirror.tape (tape (fields xs) left right) = FramedSourceLoop.marked right (frame xs left) := by
  rw [← outer_tape,TapeMirror.tape_twice]

theorem reflected_run (M : TM n) (input output : Tape) (k : Nat)
    (h : steps M ⟨.running M.start,input⟩ k = ⟨.halted .accept,output⟩) :
    steps (TapeMirror.machine M) ⟨.running (TapeMirror.machine M).start,TapeMirror.tape input⟩ k =
      ⟨.halted .accept,TapeMirror.tape output⟩ := by
  have ht := congrArg TapeMirror.config h
  rw [← TapeMirror.steps] at ht
  exact ht

end PNP.TM.MarkedFieldMirror
