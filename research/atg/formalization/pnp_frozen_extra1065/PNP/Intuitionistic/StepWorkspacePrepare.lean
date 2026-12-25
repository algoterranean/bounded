import PNP.Intuitionistic.StepContextPrepare
import PNP.TM.FramedSourceSeal

/-! Retain the generated source as a marked field and place persistent
clock/variable data after it. The output-reservation placeholder is zero;
allocating the transition workspace remains a subsequent physical operation. -/
namespace PNP.Intuitionistic.SATArithmetic.StepWorkspacePrepare

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput
open MarkedFieldOutput FixedFrameScan

def sources : List Nat := [16,16,19,26]
def counts (clock variables : Nat) := [0,0,clock,variables]
def context (fields : List (List Symbol)) (variables row states width : Nat) :=
  StepContextPrepare.prepared fields variables row states width
def closed (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString) :=
  FramedSourceSeal.fields (context fields variables row states width) 0 word
def prepared (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) :=
  closed fields variables row states width word++unary (counts clock variables)
def tail := seq (FramedSourceSeal.bankMachine 34) (MarkedFieldBatch.machine 36 sources)
def machine : TM 3375 := seq StepContextPrepare.machine tail
def runtime (fields : List (List Symbol)) (variables row states width clock written : Nat) (word : BitString) :=
  StepContextPrepare.runtime fields variables row states width written+
  FramedSourceSeal.runtime (context fields variables row states width) 0 written+
  MarkedFieldBatch.runtime (closed fields variables row states width word) sources (counts clock variables) 0
def space (variables row states width clock : Nat) := row+states+width+clock+variables+14

theorem prepared_eq (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) :
    prepared fields variables row states width clock word=
      fields++unary [variables,0,row,states,width,0,0,0,0]++[word.map bitToSymbol]++unary [0,0,clock,variables] := by
  simp only [prepared,closed,FramedSourceSeal.fields,context,StepContextPrepare.prepared,
    StepContextPrepare.saved,StepContextPrepare.counts,counts,unary,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append,List.replicate_zero]

theorem context_length (fields : List (List Symbol)) (variables row states width : Nat) :
    (context fields variables row states width).length=fields.length+8 := StepContextPrepare.prepared_length ..
theorem closed_length (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString) :
    (closed fields variables row states width word).length=fields.length+10 := by
  rw [closed,FramedSourceSeal.fields_length,context_length]
theorem prepared_length (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) :
    (prepared fields variables row states width clock word).length=fields.length+14 := by
  simp only [prepared,List.length_append,closed_length,unary_length,counts,List.length_cons,List.length_nil]
theorem closed_volume (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString) :
    volume (closed fields variables row states width word)=volume fields+variables+row+states+width+word.length := by
  rw [closed,FramedSourceSeal.fields_volume,context,StepContextPrepare.prepared_volume,Nat.add_zero]
theorem prepared_volume (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) :
    volume (prepared fields variables row states width clock word)=volume fields+2*variables+row+states+width+clock+word.length := by
  simp only [prepared,volume_append,closed_volume,unary_volume,counts,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add]
  omega
theorem closed_clean (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString) (hc : Clean fields) :
    Clean (closed fields variables row states width word) :=
  FramedSourceSeal.fields_clean _ _ _ (StepContextPrepare.prepared_clean fields variables row states width hc)
theorem prepared_clean (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) (hc : Clean fields) :
    Clean (prepared fields variables row states width clock word) :=
  clean_append (closed_clean fields variables row states width word hc) (unary_clean _)

theorem old_field (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString) (i : Nat)
    (hi : i<fields.length) :
    (closed fields variables row states width word)[i]?=fields[i]? := by
  rw [closed,FramedSourceSeal.fields,List.getElem?_append_left (by rw [context_length]; omega),
    context,StepContextPrepare.prepared,List.getElem?_append_left (by rw [StepContextPrepare.saved_length]; omega),
    StepContextPrepare.saved,List.getElem?_append_left hi]

theorem variable_field (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString)
    (hlen : fields.length=26) :
    (closed fields variables row states width word)[26]?=some (List.replicate variables .one) := by
  rw [closed,FramedSourceSeal.fields,List.getElem?_append_left (by rw [context_length,hlen]; decide),
    context,StepContextPrepare.prepared,List.getElem?_append_left (by rw [StepContextPrepare.saved_length,hlen]; decide),
    StepContextPrepare.saved,List.getElem?_append_right (by omega),hlen]
  rfl

theorem source_field (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) :
    (prepared fields variables row states width clock word)[fields.length+9]?=some (word.map bitToSymbol) := by
  rw [prepared,List.getElem?_append_left (by rw [closed_length]; omega),closed,FramedSourceSeal.fields,
    List.getElem?_append_right (by rw [context_length]; omega),context_length]
  rw [show fields.length+9-(fields.length+8)=1 by omega]
  rfl

theorem tail_field (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString) (i : Nat) :
    (prepared fields variables row states width clock word)[fields.length+10+i]?=(unary (counts clock variables))[i]? := by
  rw [prepared,List.getElem?_append_right (by rw [closed_length]; omega),closed_length]
  rw [show fields.length+10+i-(fields.length+10)=i by omega]

theorem reads (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString)
    (hlen : fields.length=26) (hz : fields[16]?=some []) (hc : fields[19]?=some (List.replicate clock .one)) :
    MarkedFieldBatch.Reads (closed fields variables row states width word) sources (counts clock variables) := by
  have hl := closed_length fields variables row states width word
  have hz' : (closed fields variables row states width word)[16]?=some [] := by rw [old_field _ _ _ _ _ _ _ (by omega)]; exact hz
  have hc' : (closed fields variables row states width word)[19]?=some (List.replicate clock .one) := by
    rw [old_field _ _ _ _ _ _ _ (by omega)]; exact hc
  exact .cons ⟨by omega,hz'⟩ (.cons ⟨by omega,hz'⟩ (.cons ⟨by omega,hc'⟩
    (.cons ⟨by omega,variable_field fields variables row states width word hlen⟩ .nil)))

theorem run (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : fields.length=26) (hc : Clean fields)
    (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one))
    (hclock : fields[19]?=some (List.replicate clock .one)) :
    ∃ k, k≤runtime fields variables row states width clock word.length word ∧
      steps machine ⟨.running machine.start,tape fields
        (RemoteAdd.suffix variables word (space variables row states width clock+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (prepared fields variables row states width clock word) (RemoteAdd.suffix 0 [] (spare+1) right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := StepContextPrepare.run fields variables row states width word (clock+variables+spare+6)
    left right hlen hc hz hr hs hw
  obtain ⟨b,hb,hu⟩ := FramedSourceSeal.bank_run (context fields variables row states width) 0 word
    (MarkedFieldBatch.space (counts clock variables)+spare+1) left right
    (StepContextPrepare.prepared_clean fields variables row states width hc)
  rw [context_length,hlen] at hu
  obtain ⟨c,hc',hv⟩ := MarkedFieldBatch.run (closed fields variables row states width word) sources (counts clock variables) []
    spare left right (closed_clean fields variables row states width word hc) (reads fields variables row states width clock word hlen hz hclock)
  rw [closed_length,hlen] at hv
  obtain ⟨d,hd,hwRun⟩ := seq_bounded_runs (FramedSourceSeal.bankMachine 34) (MarkedFieldBatch.machine 36 sources) _ _ _ b c .accept hu hv
  have he : clock+variables+spare+6+1=MarkedFieldBatch.space (counts clock variables)+spare+1+2 := by
    simp only [MarkedFieldBatch.space,counts,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega
  rw [he] at ht
  obtain ⟨k,hk,hrun⟩ := seq_bounded_runs StepContextPrepare.machine tail _ _ _ a d .accept ht hwRun
  simp only [List.length_nil] at hc'
  refine ⟨k,by simp only [runtime]; omega,?_⟩
  have hin : StepContextPrepare.space row states width+(clock+variables+spare+6)+1=
      space variables row states width clock+spare+1 := by unfold StepContextPrepare.space space; omega
  simpa only [hin] using hrun

def polynomial : Polynomial := Polynomial.add StepContextPrepare.polynomial
  (Polynomial.add FramedSourceSeal.polynomial (MarkedFieldBatch.polynomial 4))

theorem runtime_le (fields : List (List Symbol)) (variables row states width clock limit : Nat) (word : BitString)
    (hlen : fields.length=26) (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one))
    (hclock : fields[19]?=some (List.replicate clock .one))
    (h : volume fields+40+2*variables+row+states+width+clock+word.length≤limit) :
    runtime fields variables row states width clock word.length word≤polynomial.eval limit := by
  have ha := (StepContextPrepare.bounds fields variables row states width word.length limit hlen hz hr hs hw (by omega)).1
  have hb := FramedSourceSeal.runtime_le (context fields variables row states width) 0 word.length limit (by
    rw [context_length,hlen,context,StepContextPrepare.prepared_volume]; omega)
  have hc := MarkedFieldBatch.runtime_le (closed fields variables row states width word) sources (counts clock variables) 0 limit
    (reads fields variables row states width clock word hlen hz hclock) (by
      rw [closed_volume,closed_length,hlen]
      simp only [MarkedFieldBatch.space,counts,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega)
  change _≤(MarkedFieldBatch.polynomial 4).eval limit at hc
  simp only [runtime,polynomial,Polynomial.eval_add]; omega

theorem run_blank_tail (fields : List (List Symbol)) (variables row states width clock : Nat) (word : BitString)
    (left : List Symbol) (hlen : fields.length=26) (hc : Clean fields)
    (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one))
    (hclock : fields[19]?=some (List.replicate clock .one)) :
    ∃ k, k≤runtime fields variables row states width clock word.length word ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape fields (RemoteAdd.suffix variables word 0 []) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (prepared fields variables row states width clock word) (RemoteAdd.suffix 0 [] 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run fields variables row states width clock word 0 left [] hlen hc hz hr hs hw hclock
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (MarkedFieldAccess.tape_blank_tail fields variables word (space variables row states width clock+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.StepWorkspacePrepare
