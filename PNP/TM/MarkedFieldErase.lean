import PNP.TM.MarkedFieldOutput
import PNP.TM.Repeat

/-! Erase a fixed number of arbitrary mark-free fields into blank space on
the left of their final delimiter. Every cell outside the bank is preserved.
This can absorb obsolete frontend registers into the master reservation. -/
namespace PNP.TM.MarkedFieldErase

open PNP.Strings PNP.Complexity SegmentScan MarkedFieldOutput FixedFrameScan FramedOutput

def one : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.blank,.right⟩
    | 1,.mark => ⟨.halted .accept,.mark,.stay⟩
    | 1,_ => ⟨.running 1,.blank,.right⟩
    | _,s => ⟨.halted .reject,s,.stay⟩

theorem one_run (field rest left : List Symbol) (hc : ∀ s∈field, s≠.mark) :
    steps one ⟨.running one.start,tape [field] rest left⟩ (field.length+2)=
      ⟨.halted .accept,FramedSourceLoop.marked rest (List.replicate (field.length+1) .blank++left)⟩ := by
  have h0 := step_right one 0 .mark .blank (.running 1) left (field++ .mark::rest) rfl
  have h1 := scan_right one 1 (fun _ => .blank) field (.blank::left) (.mark::rest) (by
    intro s hs; have h := hc s hs; cases s <;> simp_all [one])
  have hm : field.map (fun _ => Symbol.blank)=List.replicate field.length .blank := List.map_const'
  rw [hm,List.reverse_replicate] at h1
  have h2 : steps one ⟨.running 1,fromRight (List.replicate field.length .blank++ .blank::left) (.mark::rest)⟩ 1=
      ⟨.halted .accept,FramedSourceLoop.marked rest (List.replicate field.length .blank++ .blank::left)⟩ := rfl
  have ht := chain (j:=1) h0 (chain h1 h2)
  have he : List.replicate field.length Symbol.blank++ .blank::left=
      List.replicate (field.length+1) .blank++left := by
    rw [List.replicate_succ',List.append_assoc]; rfl
  simpa only [he,show 1+(field.length+1)=field.length+2 by omega] using ht

def machine (depth : Nat) := Repeat.machine one depth
def freed (fields : List (List Symbol)) := volume fields+fields.length
def runtime (fields : List (List Symbol)) := volume fields+2*fields.length+1

theorem run (fields : List (List Symbol)) (rest left : List Symbol) (hc : Clean fields) :
    ∃ k, k≤runtime fields ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,tape fields rest left⟩ k=
        ⟨.halted .accept,FramedSourceLoop.marked rest (List.replicate (freed fields) .blank++left)⟩ := by
  induction fields generalizing left with
  | nil => exact ⟨1,by simp [runtime,volume],rfl⟩
  | cons field fields ih =>
      obtain ⟨a,ha,ht⟩ := ih (List.replicate (field.length+1) .blank++left)
        (fun f hf => hc f (List.mem_cons_of_mem field hf))
      have hu := one_run field (data fields rest) left (hc field (List.mem_cons_self ..))
      obtain ⟨k,hk,hr⟩ := seq_bounded_runs one (machine fields.length) _ _ _ (field.length+2) a .accept hu ht
      have he : freed fields+(field.length+1)=freed (field::fields) := by
        simp only [freed,volume_cons,List.length_cons]; omega
      refine ⟨k,by simp only [runtime,volume_cons,List.length_cons] at *; omega,?_⟩
      simpa only [←List.append_assoc,List.replicate_append_replicate,he] using hr

def polynomial : Polynomial := [1,2]

theorem runtime_le (fields : List (List Symbol)) (limit : Nat) (h : volume fields+fields.length≤limit) :
    runtime fields≤polynomial.eval limit := by
  simp only [runtime,polynomial,Polynomial.eval]; omega

def masterFrame (master : BitString) (gap : Nat) (left : List Symbol) :=
  (master.map bitToSymbol++List.replicate gap Symbol.blank).reverse++ .mark::left

theorem master_frame (master : BitString) (gap extra : Nat) (left : List Symbol) :
    List.replicate extra Symbol.blank++masterFrame master gap left=masterFrame master (gap+extra) left := by
  simp only [masterFrame,List.reverse_append,List.reverse_replicate,←List.append_assoc,
    List.replicate_append_replicate,Nat.add_comm extra gap]

theorem absorb_run (fields : List (List Symbol)) (master : BitString) (gap : Nat) (rest left : List Symbol)
    (hc : Clean fields) :
    ∃ k, k≤runtime fields ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,tape fields rest (masterFrame master gap left)⟩ k=
        ⟨.halted .accept,FramedSourceLoop.marked rest (masterFrame master (gap+freed fields) left)⟩ := by
  obtain ⟨k,hk,ht⟩ := run fields rest (masterFrame master gap left) hc
  rw [master_frame] at ht
  exact ⟨k,hk,ht⟩

/-- Enter after a preserved master, erase the obsolete bank into its padding,
and return to the original outer anchor. -/
def compact (depth : Nat) := seq (rightMachine 1) (seq (machine depth) (leftMachine 1))
def compactRuntime (master : BitString) (gap : Nat) (fields : List (List Symbol)) :=
  2*(master.length+gap)+2*volume fields+3*fields.length+5

theorem span_clean (master : BitString) (gap : Nat) :
    ∀ s∈master.map bitToSymbol++List.replicate gap Symbol.blank, s≠.mark := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide

theorem compact_run (fields : List (List Symbol)) (master : BitString) (gap : Nat)
    (rest left : List Symbol) (hc : Clean fields) :
    ∃ k, k≤compactRuntime master gap fields ∧
      steps (compact fields.length) ⟨.running (compact fields.length).start,
        tape ((master.map bitToSymbol++List.replicate gap .blank)::fields) rest left⟩ k=
        ⟨.halted .accept,tape [master.map bitToSymbol++List.replicate (gap+freed fields) .blank] rest left⟩ := by
  have hi := inward_run (master.map bitToSymbol++List.replicate gap .blank) (data fields rest) left (span_clean master gap)
  obtain ⟨a,ha,ht⟩ := absorb_run fields master gap rest left hc
  have ho := outward_run (master.map bitToSymbol++List.replicate (gap+freed fields) .blank) rest left
    (span_clean master (gap+freed fields))
  obtain ⟨b,hb,hu⟩ := seq_bounded_runs (machine fields.length) (leftMachine 1) _ _ _ a
    ((master.map bitToSymbol++List.replicate (gap+freed fields) Symbol.blank).length+2) .accept ht ho
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (rightMachine 1) (seq (machine fields.length) (leftMachine 1)) _ _ _
    ((master.map bitToSymbol++List.replicate gap Symbol.blank).length+2) b .accept hi hu
  refine ⟨k,?_,hr⟩
  simp only [List.length_append,List.length_map,List.length_replicate] at hk hb
  simp only [compactRuntime,runtime,freed] at *
  omega

def compactPolynomial : Polynomial := [5,3]

theorem compactRuntime_le (master : BitString) (gap : Nat) (fields : List (List Symbol)) (limit : Nat)
    (h : master.length+gap+volume fields+fields.length≤limit) :
    compactRuntime master gap fields≤compactPolynomial.eval limit := by
  simp only [compactRuntime,compactPolynomial,Polynomial.eval]; omega

end PNP.TM.MarkedFieldErase
