import PNP.TM.MarkedFieldAccess
import PNP.TM.FramedMultiply

/-! Multiply the live accumulator by a unary field at a fixed address. Both
factors are retained as two appended fields. This supplies the multiplication
step for a fixed polynomial evaluator over an otherwise arbitrary marked bank. -/
namespace PNP.TM.MarkedFieldProduct

open PNP.Strings PNP.Complexity Tape FramedOutput RemoteUnaryAppend
open MarkedFieldOutput FixedFrameScan

def saved (fields : List (List Symbol)) (index : Nat) := fields++[List.replicate index .one]
def prepared (fields : List (List Symbol)) (index factor : Nat) := saved fields index++[List.replicate factor .one]
def lift (source : Fin depth) : Fin (depth+1) := ⟨source.val,by omega⟩
def tail (depth : Nat) := seq FramedMultiply.machine (backward (depth+1))
def seek (depth : Nat) := seq (rightMachine depth) (tail depth)
def copySeek (source : Fin depth) := seq (MarkedFieldAccess.append (depth+1) (lift source)) (seek depth)
def machine (source : Fin depth) := seq (MarkedFieldCopy.save depth) (copySeek source)

theorem saved_length (fields : List (List Symbol)) (index : Nat) :
    (saved fields index).length=fields.length+1 := by simp [saved]
theorem saved_volume (fields : List (List Symbol)) (index : Nat) :
    volume (saved fields index)=volume fields+index := by
  simp only [saved,volume_append,volume_cons,List.length_replicate,show volume []=0 from rfl,Nat.add_zero]
theorem saved_clean (fields : List (List Symbol)) (index : Nat) (hc : Clean fields) : Clean (saved fields index) :=
  clean_append hc (unary_clean [index])
theorem saved_field (fields : List (List Symbol)) (index : Nat) (source : Fin fields.length) :
    (saved fields index)[source.val]?=fields[source.val]? := List.getElem?_append_left source.isLt
theorem saved_frame (fields : List (List Symbol)) (index : Nat) (left : List Symbol) :
    frame (saved fields index) left=innerFrame index (frame fields left) := by
  induction fields generalizing left with
  | nil => simp [saved,frame,innerFrame]
  | cons f fields ih => exact ih (f.reverse++ .mark::left)

def space (index factor : Nat) := index*factor+factor+2
def runtime (fields : List (List Symbol)) (source index factor written : Nat) :=
  MarkedFieldCopy.saveRuntime fields index written+
    MarkedFieldAccess.appendRuntime (saved fields index) source factor written+
    (volume fields+fields.length+1)+FramedMultiply.runtime index factor 0 written+
    (volume (saved fields index)+2*(saved fields index).length+1)

theorem run (fields : List (List Symbol)) (source : Fin fields.length) (index factor : Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) (hc : Clean fields)
    (hv : fields[source.val]?=some (List.replicate factor .one)) :
    ∃ k, k≤runtime fields source.val index factor word.length ∧
      steps (machine source) ⟨.running (machine source).start,
        tape fields (RemoteAdd.suffix index word (space index factor+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (prepared fields index factor)
            (RemoteAdd.suffix (index*factor) word (spare+1) right) left⟩ := by
  have hs : (saved fields index)[(lift source).val]?=some (List.replicate factor .one) := by
    rw [show (lift source).val=source.val from rfl,saved_field]; exact hv
  obtain ⟨a,ha,ht⟩ := MarkedFieldCopy.save_run fields index word (factor+index*factor+spare+1) left right hc
  obtain ⟨b,hb,hu⟩ := MarkedFieldAccess.append_run (saved fields index) (lift source) factor word
    (index*factor+spare) left right (saved_length fields index) (saved_clean fields index hc) hs
  have hn := MarkedFieldOutput.forward_run fields
    (data [List.replicate index .one,List.replicate factor .one] (RemoteAdd.suffix 0 word (index*factor+spare+1) right)) left hc
  obtain ⟨c,hc',hw⟩ := FramedMultiply.run index factor 0 word spare (frame fields left) right
  obtain ⟨d,hd,hx⟩ := backward_run (saved fields index)
    (data [List.replicate factor .one] (RemoteAdd.suffix (index*factor) word (spare+1) right)) left
    (saved_clean fields index hc)
  rw [saved_length,saved_frame] at hx
  simp only [Nat.zero_add] at hw
  obtain ⟨e,he,hy⟩ := seq_bounded_runs FramedMultiply.machine (backward (fields.length+1))
    _ _ _ c d .accept hw hx
  obtain ⟨f,hf,hz⟩ := seq_bounded_runs (rightMachine fields.length) (tail fields.length)
    _ _ _ (volume fields+fields.length+1) e .accept hn hy
  have hinput : tape (prepared fields index factor) (RemoteAdd.suffix 0 word (index*factor+spare+1) right) left=
      tape fields (data [List.replicate index .one,List.replicate factor .one]
        (RemoteAdd.suffix 0 word (index*factor+spare+1) right)) left := by
    simp only [prepared,saved,tape,data_append,data,List.append_assoc]
  rw [←hinput] at hz
  obtain ⟨g,hg,hgRun⟩ := seq_bounded_runs (MarkedFieldAccess.append (fields.length+1) (lift source)) (seek fields.length)
    _ _ _ b f .accept hu hz
  have hcap : factor+index*factor+spare+1+1=factor+(index*factor+spare)+2 := by omega
  rw [hcap] at ht
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldCopy.save fields.length) (copySeek source)
    _ _ _ a g .accept ht hgRun
  change b≤MarkedFieldAccess.appendRuntime (saved fields index) source.val factor word.length at hb
  refine ⟨k,by simp only [runtime]; omega,?_⟩
  simpa only [space,prepared,tape,data_append,data,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hr

theorem run_at (fields : List (List Symbol)) (source : Fin depth) (index factor : Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) (hlen : fields.length=depth)
    (hc : Clean fields) (hv : fields[source.val]?=some (List.replicate factor .one)) :
    ∃ k, k≤runtime fields source.val index factor word.length ∧
      steps (machine source) ⟨.running (machine source).start,
        tape fields (RemoteAdd.suffix index word (space index factor+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (prepared fields index factor)
            (RemoteAdd.suffix (index*factor) word (spare+1) right) left⟩ := by
  subst depth
  exact run fields source index factor word spare left right hc hv

def polynomial : Polynomial := Polynomial.add [12,7]
  (Polynomial.add (Polynomial.compose MarkedFieldCopy.appendPolynomial [1,1]) FramedMultiply.polynomial)
def spacePolynomial : Polynomial := [2,1,1]
def growthPolynomial : Polynomial := [2,2,1]

theorem bounds (fields : List (List Symbol)) (source : Fin fields.length) (index factor written limit : Nat)
    (hv : fields[source.val]?=some (List.replicate factor .one))
    (h : volume fields+fields.length+index+written≤limit) :
    runtime fields source.val index factor written≤polynomial.eval limit ∧
      space index factor≤spacePolynomial.eval limit ∧
      volume (prepared fields index factor)+(prepared fields index factor).length+index*factor+written≤growthPolynomial.eval limit := by
  have hf : factor≤volume fields := by
    have hh := congrArg volume (MarkedFieldAccess.split fields source.val factor source.isLt hv)
    simp only [volume_append,volume_cons,List.length_replicate] at hh; omega
  have hsave : MarkedFieldCopy.saveRuntime fields index written≤4*limit+8 := by
    simp only [MarkedFieldCopy.saveRuntime]; omega
  have hcopy := MarkedFieldAccess.appendRuntime_le (saved fields index) source.val factor written (limit+1)
    (by rw [saved_length]; omega) (by rw [saved_field]; exact hv)
    (by rw [saved_length,saved_volume]; omega)
  have hprod := FramedMultiply.runtime_le index factor 0 written limit (by omega)
  have hmul := Nat.mul_le_mul (show index≤limit by omega) (show factor≤limit by omega)
  have he : polynomial.eval limit=12+7*limit+MarkedFieldCopy.appendPolynomial.eval (limit+1)+FramedMultiply.polynomial.eval limit := by
    rw [polynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_compose]
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    rw [Nat.add_comm 1 limit]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [he,runtime,saved_length,saved_volume]; omega
  · have he' : spacePolynomial.eval limit=2+limit+limit*limit := by
      simp [spacePolynomial,Polynomial.eval,Nat.mul_add,Nat.add_assoc]
    rw [he',space]; omega
  · have he' : growthPolynomial.eval limit=2+2*limit+limit*limit := by
      simp [growthPolynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_assoc]
    rw [he']
    simp only [prepared,volume_append,volume_cons,List.length_replicate,show volume []=0 from rfl,
      Nat.add_zero,List.length_append,List.length_cons,List.length_nil,saved_length,saved_volume]
    omega

theorem run_blank_tail (fields : List (List Symbol)) (source : Fin fields.length) (index factor : Nat)
    (word : BitString) (left : List Symbol) (hc : Clean fields)
    (hv : fields[source.val]?=some (List.replicate factor .one)) :
    ∃ k, k≤runtime fields source.val index factor word.length ∧ ∃ actual,
      steps (machine source) ⟨.running (machine source).start,
        tape fields (RemoteAdd.suffix index word 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (prepared fields index factor) (RemoteAdd.suffix (index*factor) word 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run fields source index factor word 0 left [] hc hv
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (machine source)
    (MarkedFieldAccess.tape_blank_tail fields index word (space index factor+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

end PNP.TM.MarkedFieldProduct
