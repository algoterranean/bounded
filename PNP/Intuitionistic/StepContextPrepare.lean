import PNP.TM.MarkedFieldBatch

/-! Save the tableau variable count, then copy the seven adjacent-row
context fields without changing the retained bank or accumulated source. -/
namespace PNP.Intuitionistic.SATArithmetic.StepContextPrepare

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput
open MarkedFieldOutput FixedFrameScan

def sources : List Nat := [16,18,8,4,16,16,16]
def counts (row states width : Nat) : List Nat := [0,row,states,width,0,0,0]
def saved (fields : List (List Symbol)) (variables : Nat) := fields++unary [variables]
def prepared (fields : List (List Symbol)) (variables row states width : Nat) :=
  saved fields variables++unary (counts row states width)
def machine : TM 1964 := seq (MarkedFieldCopy.save 26) (MarkedFieldBatch.machine 27 sources)
def runtime (fields : List (List Symbol)) (variables row states width written : Nat) :=
  MarkedFieldCopy.saveRuntime fields variables written+
    MarkedFieldBatch.runtime (saved fields variables) sources (counts row states width) written
def space (row states width : Nat) := row+states+width+8

theorem saved_length (fields : List (List Symbol)) (variables : Nat) :
    (saved fields variables).length=fields.length+1 := by simp [saved,unary_length]
theorem saved_volume (fields : List (List Symbol)) (variables : Nat) :
    volume (saved fields variables)=volume fields+variables := by
  simp only [saved,volume_append,unary_volume,List.sum_cons,List.sum_nil,Nat.add_zero]
theorem prepared_length (fields : List (List Symbol)) (variables row states width : Nat) :
    (prepared fields variables row states width).length=fields.length+8 := by
  simp [prepared,saved_length,unary_length,counts]
theorem prepared_volume (fields : List (List Symbol)) (variables row states width : Nat) :
    volume (prepared fields variables row states width)=volume fields+variables+row+states+width := by
  simp only [prepared,volume_append,saved_volume,unary_volume,counts,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add]
  omega
theorem prepared_clean (fields : List (List Symbol)) (variables row states width : Nat) (hc : Clean fields) :
    Clean (prepared fields variables row states width) := clean_append (clean_append hc (unary_clean _)) (unary_clean _)

theorem reads (fields : List (List Symbol)) (row states width : Nat) (hlen : fields.length=26)
    (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one)) :
    MarkedFieldBatch.Reads fields sources (counts row states width) :=
  .cons ⟨by omega,hz⟩ (.cons ⟨by omega,hr⟩ (.cons ⟨by omega,hs⟩ (.cons ⟨by omega,hw⟩
    (.cons ⟨by omega,hz⟩ (.cons ⟨by omega,hz⟩ (.cons ⟨by omega,hz⟩ .nil))))))

theorem run (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : fields.length=26) (hc : Clean fields)
    (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one)) :
    ∃ k, k≤runtime fields variables row states width word.length ∧
      steps machine ⟨.running machine.start,tape fields
        (RemoteAdd.suffix variables word (space row states width+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (prepared fields variables row states width) (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := MarkedFieldCopy.save_run fields variables word
    (MarkedFieldBatch.space (counts row states width)+spare) left right hc
  rw [hlen] at ht
  have hc' : Clean (saved fields variables) := clean_append hc (unary_clean _)
  obtain ⟨b,hb,hu⟩ := MarkedFieldBatch.run (saved fields variables) sources (counts row states width) word spare left right hc'
    (MarkedFieldBatch.reads_append fields _ _ _ (reads fields row states width hlen hz hr hs hw))
  rw [saved_length,hlen] at hu
  obtain ⟨k,hk,htotal⟩ := seq_bounded_runs (MarkedFieldCopy.save 26) (MarkedFieldBatch.machine 27 sources) _ _ _ a b .accept ht hu
  refine ⟨k,by simp only [runtime]; omega,?_⟩
  have hin : MarkedFieldBatch.space (counts row states width)+spare+2=space row states width+spare+1 := by
    simp only [MarkedFieldBatch.space,counts,space,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega
  simpa only [hin] using htotal

def polynomial : Polynomial := Polynomial.add [8,4] (MarkedFieldBatch.polynomial 7)
def spacePolynomial : Polynomial := [8,1]

theorem bounds (fields : List (List Symbol)) (variables row states width written limit : Nat) (hlen : fields.length=26)
    (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one))
    (h : volume fields+34+variables+row+states+width+written≤limit) :
    runtime fields variables row states width written≤polynomial.eval limit ∧
      space row states width≤spacePolynomial.eval limit := by
  have ha : MarkedFieldCopy.saveRuntime fields variables written≤Polynomial.eval [8,4] limit := by
    simp only [MarkedFieldCopy.saveRuntime,hlen,Polynomial.eval]; omega
  have hb := MarkedFieldBatch.runtime_le (saved fields variables) sources (counts row states width) written limit
    (MarkedFieldBatch.reads_append fields _ _ _ (reads fields row states width hlen hz hr hs hw)) (by
      simp only [saved_volume,saved_length,hlen,MarkedFieldBatch.space,counts,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      omega)
  constructor
  · change _≤(MarkedFieldBatch.polynomial 7).eval limit at hb
    simp only [runtime,polynomial,Polynomial.eval_add]; omega
  · simp only [space,spacePolynomial,Polynomial.eval]; omega

theorem run_blank_tail (fields : List (List Symbol)) (variables row states width : Nat) (word : BitString)
    (left : List Symbol) (hlen : fields.length=26) (hc : Clean fields)
    (hz : fields[16]?=some []) (hr : fields[18]?=some (List.replicate row .one))
    (hs : fields[8]?=some (List.replicate states .one)) (hw : fields[4]?=some (List.replicate width .one)) :
    ∃ k, k≤runtime fields variables row states width word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape fields (RemoteAdd.suffix variables word 0 []) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (prepared fields variables row states width) (RemoteAdd.suffix 0 word 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run fields variables row states width word 0 left [] hlen hc hz hr hs hw
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (MarkedFieldAccess.tape_blank_tail fields variables word (space row states width+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.StepContextPrepare
