import PNP.TM.MarkedFieldOutput

/-! Grow a unary field to the left into one reserved blank. The marked
prefix, binary output and arbitrary right frame stay at their physical cells.
Only the boundary before the final counter moves. -/
namespace PNP.TM.MarkedTailIncrement

open PNP.Strings SegmentScan MarkedFieldOutput FixedFrameScan

def shift : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.one,.left⟩
    | 1,.blank => ⟨.halted .accept,.mark,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem shift_run (left rest : List Symbol) :
    steps shift ⟨.running shift.start,FramedSourceLoop.marked rest (.blank::left)⟩ 2 =
      ⟨.halted .accept,FramedSourceLoop.marked (.one::rest) left⟩ := rfl

def field (word : BitString) (capacity : Nat) := word.map bitToSymbol++List.replicate capacity Symbol.blank
def fields (prefixFields : List (List Symbol)) (word : BitString) (capacity : Nat) :=
  prefixFields++[field word capacity]

def tail (depth : Nat) := seq shift (backward (depth+1))
def machine (depth : Nat) := seq (rightMachine (depth+1)) (tail depth)

theorem frame_append (a b : List (List Symbol)) (left : List Symbol) :
    frame (a++b) left = frame b (frame a left) := by
  induction a generalizing left with
  | nil => rfl
  | cons f a ih => exact ih (f.reverse++ .mark::left)

theorem field_clean (word : BitString) (capacity : Nat) : Clean [field word capacity] := by
  intro f hf s hs
  have he := List.mem_singleton.mp hf
  subst f
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide

theorem frame_succ (prefixFields : List (List Symbol)) (word : BitString) (spare : Nat) (left : List Symbol) :
    frame (fields prefixFields word (spare+1)) left = .blank::frame (fields prefixFields word spare) left := by
  simp only [fields,frame_append,frame,field,List.reverse_append,List.reverse_replicate]
  rw [List.replicate_succ]
  rfl

def runtime (prefixFields : List (List Symbol)) (word : BitString) (spare : Nat) :=
  2*(volume prefixFields+word.length+spare)+3*prefixFields.length+8

theorem run (prefixFields : List (List Symbol)) (word : BitString) (spare : Nat) (left rest : List Symbol)
    (hc : Clean prefixFields) :
    ∃ k, k ≤ runtime prefixFields word spare ∧
      steps (machine prefixFields.length)
        ⟨.running (machine prefixFields.length).start,tape (fields prefixFields word (spare+1)) rest left⟩ k =
        ⟨.halted .accept,tape (fields prefixFields word spare) (.one::rest) left⟩ := by
  have hlen (cap : Nat) : (fields prefixFields word cap).length = prefixFields.length+1 := by
    simp only [fields,List.length_append,List.length_cons,List.length_nil]
  have hvol (cap : Nat) : volume (fields prefixFields word cap) = volume prefixFields+word.length+cap := by
    simp only [fields,volume_append,volume_cons,show volume []=0 by rfl,field,List.length_append,
      List.length_map,List.length_replicate,Nat.add_zero,Nat.add_assoc]
  have h0 := forward_run (fields prefixFields word (spare+1)) rest left (clean_append hc (field_clean word _))
  rw [hlen,frame_succ] at h0
  have h1 := shift_run (frame (fields prefixFields word spare) left) rest
  obtain ⟨a,ha,h2⟩ := backward_run (fields prefixFields word spare) (.one::rest) left (clean_append hc (field_clean word _))
  rw [hlen] at h2
  obtain ⟨b,hb,hb'⟩ := seq_bounded_runs shift (backward (prefixFields.length+1)) _ _ _ 2 a .accept h1 h2
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (rightMachine (prefixFields.length+1)) (tail prefixFields.length)
    _ _ _ (volume (fields prefixFields word (spare+1))+(prefixFields.length+1)+1) b .accept h0 hb'
  refine ⟨k,?_,hr⟩
  simp only [hvol,hlen] at ha hk
  simp only [runtime]
  omega

end PNP.TM.MarkedTailIncrement
