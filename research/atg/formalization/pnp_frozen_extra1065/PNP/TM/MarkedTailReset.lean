import PNP.TM.MarkedTailIncrement

/-! Reset the final persistent unary counter by moving its near delimiter
right. Erased counter cells become output-reservation blanks. The output,
all earlier fields and the arbitrary frame after the far delimiter stay put. -/
namespace PNP.TM.MarkedTailReset

open PNP.Strings SegmentScan MarkedFieldOutput FixedFrameScan
open MarkedTailIncrement (field fields)

def clear : TM 3 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.blank,.right⟩
    | 1,.one => ⟨.running 1,.blank,.right⟩
    | 1,.mark => ⟨.running 2,.mark,.left⟩
    | 2,.blank => ⟨.halted .accept,.mark,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem clear_run (action : Nat) (left right : List Symbol) :
    steps clear ⟨.running clear.start,FramedSourceLoop.marked (List.replicate action .one++ .mark::right) left⟩ (action+3) =
      ⟨.halted .accept,FramedSourceLoop.marked (.mark::right) (List.replicate action .blank++left)⟩ := by
  have h0 := step_right clear 0 .mark .blank (.running 1) left (List.replicate action .one++ .mark::right) rfl
  have h0' : steps clear
      ⟨.running clear.start,FramedSourceLoop.marked (List.replicate action .one++ .mark::right) left⟩ 1 =
      ⟨.running 1,fromRight (.blank::left) (List.replicate action .one++ .mark::right)⟩ := h0
  have h1 := scan_right clear 1 (fun _ => .blank) (List.replicate action .one) (.blank::left) (.mark::right) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate,List.reverse_replicate,List.length_replicate] at h1
  have he : List.replicate action Symbol.blank++ .blank::left = .blank::(List.replicate action .blank++left) := by
    have hh : List.replicate action Symbol.blank++[.blank]=List.replicate (action+1) .blank := List.replicate_succ'.symm
    have hh' := congrArg (fun xs => xs++left) hh
    simpa only [List.replicate_succ,List.cons_append,List.nil_append,List.append_assoc] using hh'
  rw [he] at h1
  have h2 : steps clear ⟨.running 1,fromRight (.blank::(List.replicate action .blank++left)) (.mark::right)⟩ 2 =
      ⟨.halted .accept,FramedSourceLoop.marked (.mark::right) (List.replicate action .blank++left)⟩ := rfl
  have ht : steps clear ⟨.running clear.start,FramedSourceLoop.marked (List.replicate action .one++ .mark::right) left⟩
      (1+action+2) = ⟨.halted .accept,FramedSourceLoop.marked (.mark::right) (List.replicate action .blank++left)⟩ := by
    rw [steps_add,steps_add,h0',h1]; exact h2
  simpa only [show 1+action+2=action+3 by omega] using ht

theorem frame_add (prefixFields : List (List Symbol)) (word : BitString) (capacity action : Nat) (left : List Symbol) :
    frame (fields prefixFields word (capacity+action)) left = List.replicate action .blank++frame (fields prefixFields word capacity) left := by
  have he : List.replicate (capacity+action) Symbol.blank=List.replicate action .blank++List.replicate capacity .blank := by
    rw [List.replicate_append_replicate,Nat.add_comm]
  simp only [fields,MarkedTailIncrement.frame_append,frame,field,List.reverse_append,List.reverse_replicate]
  rw [he]
  simp only [List.append_assoc]

def tail (depth : Nat) := seq clear (backward (depth+1))
def machine (depth : Nat) := seq (rightMachine (depth+1)) (tail depth)
def runtime (prefixFields : List (List Symbol)) (word : BitString) (capacity action : Nat) :=
  2*(volume prefixFields+word.length+capacity+action)+3*prefixFields.length+8

theorem run (prefixFields : List (List Symbol)) (word : BitString) (capacity action : Nat) (left right : List Symbol)
    (hc : Clean prefixFields) :
    ∃ k, k ≤ runtime prefixFields word capacity action ∧
      steps (machine prefixFields.length) ⟨.running (machine prefixFields.length).start,
        tape (fields prefixFields word capacity) (List.replicate action .one++ .mark::right) left⟩ k =
        ⟨.halted .accept,tape (fields prefixFields word (capacity+action)) (.mark::right) left⟩ := by
  have hlen (cap : Nat) : (fields prefixFields word cap).length=prefixFields.length+1 := by
    simp only [fields,List.length_append,List.length_cons,List.length_nil]
  have hvol (cap : Nat) : volume (fields prefixFields word cap)=volume prefixFields+word.length+cap := by
    simp only [fields,volume_append,volume_cons,show volume []=0 by rfl,field,List.length_append,
      List.length_map,List.length_replicate,Nat.add_zero,Nat.add_assoc]
  have h0 := forward_run (fields prefixFields word capacity) (List.replicate action .one++ .mark::right) left
    (clean_append hc (MarkedTailIncrement.field_clean word _))
  rw [hlen] at h0
  have h1 := clear_run action (frame (fields prefixFields word capacity) left) right
  rw [← frame_add] at h1
  obtain ⟨a,ha,h2⟩ := backward_run (fields prefixFields word (capacity+action)) (.mark::right) left
    (clean_append hc (MarkedTailIncrement.field_clean word _))
  rw [hlen] at h2
  obtain ⟨b,hb,hb'⟩ := seq_bounded_runs clear (backward (prefixFields.length+1)) _ _ _ (action+3) a .accept h1 h2
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (rightMachine (prefixFields.length+1)) (tail prefixFields.length) _ _ _
    (volume (fields prefixFields word capacity)+(prefixFields.length+1)+1) b .accept h0 hb'
  refine ⟨k,?_,hr⟩
  simp only [hvol,hlen] at ha hk
  simp only [runtime]
  omega

end PNP.TM.MarkedTailReset
