import PNP.TM.MarkedFieldAccess
import PNP.Intuitionistic.FinalConstraintSource

/-! Prepare final acceptance from an eighteen-field marked bank with clock
at position 3, state count at position 8, and row width in the accumulator.
The original bank and accumulated source survive; one row-width backup is
retained before the final writer's clock/row-width/state-count arguments. -/
namespace PNP.Intuitionistic.SATArithmetic.FinalSourcePrepare

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput
open MarkedFieldOutput FixedFrameScan

set_option maxHeartbeats 400000

def saved (fields : List (List Symbol)) (row : Nat) := fields++unary [row]
def clocked (fields : List (List Symbol)) (row clock : Nat) := saved fields row++unary [clock]
def prepared (fields : List (List Symbol)) (row clock : Nat) := clocked fields row clock++unary [row]

def loadStates := MarkedFieldAccess.add 21 ⟨8,by decide⟩
def copyRow := MarkedFieldAccess.append 20 ⟨18,by decide⟩
def copyClock := MarkedFieldAccess.append 19 ⟨3,by decide⟩
def load := seq loadStates (FixedFrameScan.rightMachine 19)
def rows := seq copyRow load
def clocks := seq copyClock rows
def machine : TM 560 := seq (MarkedFieldCopy.save 18) clocks

def space (row clock states : Nat) : Nat := clock+row+states+3
def runtime (fields : List (List Symbol)) (row clock states written : Nat) : Nat :=
  MarkedFieldCopy.saveRuntime fields row written+
  MarkedFieldAccess.appendRuntime (saved fields row) 3 clock written+
  MarkedFieldAccess.appendRuntime (clocked fields row clock) 18 row written+
  MarkedFieldAccess.runtime (prepared fields row clock) 8 states 0 written+
  volume fields+row+20

theorem saved_length (fields : List (List Symbol)) (row : Nat) : (saved fields row).length=fields.length+1 := by
  simp only [saved,List.length_append,unary_length,List.length_cons,List.length_nil]
theorem clocked_length (fields : List (List Symbol)) (row clock : Nat) :
    (clocked fields row clock).length=fields.length+2 := by
  simp only [clocked,List.length_append,saved_length,unary_length,List.length_cons,List.length_nil]
theorem prepared_length (fields : List (List Symbol)) (row clock : Nat) :
    (prepared fields row clock).length=fields.length+3 := by
  simp only [prepared,List.length_append,clocked_length,unary_length,List.length_cons,List.length_nil]

theorem saved_volume (fields : List (List Symbol)) (row : Nat) : volume (saved fields row)=volume fields+row := by
  simp only [saved,volume_append,unary_volume,List.sum_cons,List.sum_nil,Nat.add_zero]
theorem clocked_volume (fields : List (List Symbol)) (row clock : Nat) :
    volume (clocked fields row clock)=volume fields+row+clock := by
  simp only [clocked,volume_append,saved_volume,unary_volume,List.sum_cons,List.sum_nil,Nat.add_zero]
theorem prepared_volume (fields : List (List Symbol)) (row clock : Nat) :
    volume (prepared fields row clock)=volume fields+row+clock+row := by
  simp only [prepared,volume_append,clocked_volume,unary_volume,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem frame_snoc (fields : List (List Symbol)) (count : Nat) (left : List Symbol) :
    frame (fields++unary [count]) left=RemoteUnaryAppend.innerFrame count (frame fields left) := by
  induction fields generalizing left with
  | nil => simp only [List.nil_append,unary,List.map_cons,List.map_nil,frame,List.reverse_replicate,RemoteUnaryAppend.innerFrame]
  | cons field fields ih => simp only [List.cons_append,frame,ih]

theorem prepared_frame (fields : List (List Symbol)) (row clock : Nat) (left : List Symbol) :
    frame (prepared fields row clock) left=
      RemoteUnaryAppend.innerFrame row (RemoteUnaryAppend.innerFrame clock (frame (saved fields row) left)) := by
  rw [prepared,frame_snoc,clocked,frame_snoc]

theorem prepared_clean (fields : List (List Symbol)) (row clock : Nat) (hc : Clean fields) :
    Clean (prepared fields row clock) :=
  clean_append (clean_append (clean_append hc (unary_clean _)) (unary_clean _)) (unary_clean _)

theorem saved_clock (fields : List (List Symbol)) (row clock : Nat) (hlen : fields.length=18)
    (hc : fields[3]?=some (List.replicate clock .one)) :
    (saved fields row)[3]?=some (List.replicate clock .one) := by
  rw [saved,List.getElem?_append_left (by omega)]
  exact hc
theorem clocked_row (fields : List (List Symbol)) (row clock : Nat) (hlen : fields.length=18) :
    (clocked fields row clock)[18]?=some (List.replicate row .one) := by
  rw [clocked,List.getElem?_append_left (by rw [saved_length,hlen]; decide),saved,
    List.getElem?_append_right (by omega),hlen]
  rfl
theorem prepared_states (fields : List (List Symbol)) (row clock states : Nat) (hlen : fields.length=18)
    (hs : fields[8]?=some (List.replicate states .one)) :
    (prepared fields row clock)[8]?=some (List.replicate states .one) := by
  rw [prepared,List.getElem?_append_left (by rw [clocked_length,hlen]; decide),
    clocked,List.getElem?_append_left (by rw [saved_length,hlen]; decide),
    saved,List.getElem?_append_left (by omega)]
  exact hs

theorem output_layout (fields : List (List Symbol)) (row clock states : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    tape (prepared fields row clock) (RemoteAdd.suffix states word capacity right) left=
      tape (saved fields row) (List.replicate clock .one++ .mark::
        (List.replicate row .one++ .mark::RemoteAdd.suffix states word capacity right)) left := by
  simp only [prepared,clocked,tape,data_append,unary,List.map_cons,List.map_nil,data]

theorem run (fields : List (List Symbol)) (row clock states : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) (hlen : fields.length=18) (hc : Clean fields)
    (hclock : fields[3]?=some (List.replicate clock .one)) (hstates : fields[8]?=some (List.replicate states .one)) :
    ∃ k, k≤runtime fields row clock states word.length ∧
      steps machine ⟨.running machine.start,tape fields
        (RemoteAdd.suffix row word (space row clock states+spare+1) right) left⟩ k=
          ⟨.halted .accept,RemoteAdd.inputTape clock row states word (spare+1) (frame (saved fields row) left) right⟩ := by
  have hclean1 : Clean (saved fields row) := clean_append hc (unary_clean _)
  have hclean2 : Clean (clocked fields row clock) := clean_append hclean1 (unary_clean _)
  have hclean3 : Clean (prepared fields row clock) := clean_append hclean2 (unary_clean _)
  obtain ⟨a,ha,ht⟩ := MarkedFieldCopy.save_run fields row word (clock+row+states+spare+2) left right hc
  rw [hlen] at ht
  obtain ⟨b,hb,hu⟩ := MarkedFieldAccess.append_run (n:=19) (saved fields row) ⟨3,by decide⟩ clock word
    (row+states+spare+1) left right (by rw [saved_length,hlen]) hclean1 (saved_clock fields row clock hlen hclock)
  obtain ⟨c,hc',hv⟩ := MarkedFieldAccess.append_run (n:=20) (clocked fields row clock) ⟨18,by decide⟩ row word
    (states+spare) left right (by rw [clocked_length,hlen]) hclean2 (clocked_row fields row clock hlen)
  obtain ⟨d,hd,hw⟩ := MarkedFieldAccess.add_run (n:=21) (prepared fields row clock) ⟨8,by decide⟩ states 0 word
    spare left right (by rw [prepared_length,hlen]) hclean3 (prepared_states fields row clock states hlen hstates)
  simp only [Nat.zero_add] at hw
  have hforward := forward_run (saved fields row)
    (List.replicate clock .one++ .mark::(List.replicate row .one++ .mark::RemoteAdd.suffix states word (spare+1) right)) left hclean1
  rw [saved_length,hlen,saved_volume] at hforward
  rw [←output_layout fields row clock states word (spare+1) left right] at hforward
  obtain ⟨e,he,hx⟩ := seq_bounded_runs loadStates (FixedFrameScan.rightMachine 19) _ _ _ d (volume fields+row+19+1) .accept hw hforward
  have he1 : clock+row+states+spare+2+1=clock+(row+states+spare+1)+2 := by omega
  have he2 : row+states+spare+1+1=row+(states+spare)+2 := by omega
  rw [he1] at ht
  rw [he2] at hu
  obtain ⟨f,hf,hy⟩ := seq_bounded_runs copyRow load _ _ _ c e .accept hv hx
  obtain ⟨g,hg,hz⟩ := seq_bounded_runs copyClock rows _ _ _ b f .accept hu hy
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldCopy.save 18) clocks _ _ _ a g .accept ht hz
  change b≤MarkedFieldAccess.appendRuntime (saved fields row) 3 clock word.length at hb
  change c≤MarkedFieldAccess.appendRuntime (clocked fields row clock) 18 row word.length at hc'
  change d≤MarkedFieldAccess.runtime (prepared fields row clock) 8 states 0 word.length at hd
  refine ⟨k,by simp only [runtime]; omega,?_⟩
  have hin : clock+row+states+spare+2+2=space row clock states+spare+1 := by unfold space; omega
  simpa only [hin] using hr

def polynomial : Polynomial := Polynomial.compose [64,64,12] [3,2]
def spacePolynomial : Polynomial := [3,1]

theorem bounds (fields : List (List Symbol)) (row clock states written limit : Nat) (hlen : fields.length=18)
    (hclock : fields[3]?=some (List.replicate clock .one)) (hstates : fields[8]?=some (List.replicate states .one))
    (h : volume fields+18+row+clock+states+written≤limit) :
    runtime fields row clock states written≤polynomial.eval limit ∧ space row clock states≤spacePolynomial.eval limit := by
  let bound := 2*limit+3
  have ha : MarkedFieldCopy.saveRuntime fields row written≤Polynomial.eval [8,4] bound := by
    simp only [MarkedFieldCopy.saveRuntime,hlen,Polynomial.eval]; dsimp [bound]; omega
  have hb := MarkedFieldAccess.appendRuntime_le (saved fields row) 3 clock written bound
    (by rw [saved_length,hlen]; decide) (saved_clock fields row clock hlen hclock)
    (by rw [saved_volume,saved_length,hlen]; dsimp [bound]; omega)
  have hc := MarkedFieldAccess.appendRuntime_le (clocked fields row clock) 18 row written bound
    (by rw [clocked_length,hlen]; decide) (clocked_row fields row clock hlen)
    (by rw [clocked_volume,clocked_length,hlen]; dsimp [bound]; omega)
  have hd := MarkedFieldAccess.runtime_le (prepared fields row clock) 8 states 0 written bound
    (by rw [prepared_length,hlen]; decide) (prepared_states fields row clock states hlen hstates)
    (by rw [prepared_volume,prepared_length,hlen]; dsimp [bound]; omega)
  have he : volume fields+row+20≤Polynomial.eval [20,1] bound := by simp only [Polynomial.eval]; dsimp [bound]; omega
  have hm : runtime fields row clock states written≤Polynomial.eval [64,64,12] bound := by
    simp only [runtime,MarkedFieldCopy.appendPolynomial,MarkedFieldCopy.polynomial,Polynomial.eval,
      Nat.mul_zero,Nat.add_zero,Nat.mul_add,←Nat.mul_assoc] at *
    omega
  constructor
  · simpa only [polynomial,Polynomial.eval_compose,Polynomial.eval,Nat.mul_zero,Nat.add_zero,
      Nat.mul_comm limit 2,Nat.add_comm 3, bound] using hm
  · simp only [space,spacePolynomial,Polynomial.eval]; omega

theorem run_blank_tail (fields : List (List Symbol)) (row clock states : Nat) (word : BitString)
    (left : List Symbol) (hlen : fields.length=18) (hc : Clean fields)
    (hclock : fields[3]?=some (List.replicate clock .one)) (hstates : fields[8]?=some (List.replicate states .one)) :
    ∃ k, k≤runtime fields row clock states word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape fields (RemoteAdd.suffix row word 0 []) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (RemoteAdd.inputTape clock row states word 0 (frame (saved fields row) left) []) := by
  obtain ⟨k,hk,ht⟩ := run fields row clock states word 0 left [] hlen hc hclock hstates
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (MarkedFieldAccess.tape_blank_tail fields row word (space row clock states+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.FinalSourcePrepare
