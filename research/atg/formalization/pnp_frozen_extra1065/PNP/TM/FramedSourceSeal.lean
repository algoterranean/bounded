import PNP.TM.MarkedFieldAccess
import PNP.TM.MarkedTailIncrement
import PNP.TM.BinarySpan

/-! Close an accumulated binary source with a physical delimiter and create
a new zero accumulator after it. The original accumulator and source become
two preserved marked fields, so later copying can cross the source itself. -/
namespace PNP.TM.FramedSourceSeal

open PNP.Strings PNP.Complexity Tape SegmentScan FramedOutput MarkedFieldOutput FixedFrameScan

def closing : TM 4 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.mark,.right⟩
    | 1,.zero | 1,.one => ⟨.running 1,s,.right⟩
    | 1,.blank => ⟨.running 2,.mark,.right⟩
    | 2,.blank => ⟨.running 3,.mark,.left⟩
    | 3,.mark => ⟨.halted .accept,.mark,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem seal_run (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps closing ⟨.running closing.start,FramedSourceLoop.marked
      (word.map bitToSymbol++List.replicate (spare+2) .blank++right) left⟩ (word.length+4)=
        ⟨.halted .accept,layout 0 [] spare (BinarySpan.frame word left) right⟩ := by
  have h0 := step_right closing 0 .mark .mark (.running 1) left
    (word.map bitToSymbol++List.replicate (spare+2) .blank++right) rfl
  have h1 := FramedOutput.scan_bits_right closing 1 word (.mark::left)
    (List.replicate (spare+2) .blank++right) (by intro b; cases b <;> rfl)
  have h2 : steps closing ⟨.running 1,fromRight (BinarySpan.frame word left)
      (List.replicate (spare+2) .blank++right)⟩ 3=
        ⟨.halted .accept,layout 0 [] spare (BinarySpan.frame word left) right⟩ := rfl
  simp only [List.append_assoc] at h0
  have h := chain (j:=1) h0 (chain h1 h2)
  simpa only [List.append_assoc,show 1+(word.length+3)=word.length+4 by omega] using h

def machine : TM 6 := seq RemoteUnaryAppend.inward closing

theorem run (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤index+word.length+6 ∧
      steps machine ⟨.running machine.start,layout index word (spare+2) left right⟩ k=
        ⟨.halted .accept,layout 0 [] spare (BinarySpan.frame word (RemoteUnaryAppend.innerFrame index left)) right⟩ := by
  have h0 := FramedSourceLoop.inward_run index
    (word.map bitToSymbol++List.replicate (spare+2) .blank++right) left
  have h1 := seal_run word spare (RemoteUnaryAppend.innerFrame index left) right
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs RemoteUnaryAppend.inward closing _ _ _ (index+2) (word.length+4) .accept h0 h1
  exact ⟨k,by omega,ht⟩

def fields (bank : List (List Symbol)) (index : Nat) (word : BitString) :=
  bank++[List.replicate index .one,word.map bitToSymbol]

theorem fields_length (bank : List (List Symbol)) (index : Nat) (word : BitString) :
    (fields bank index word).length=bank.length+2 := by simp only [fields,List.length_append,List.length_cons,List.length_nil]
theorem fields_volume (bank : List (List Symbol)) (index : Nat) (word : BitString) :
    volume (fields bank index word)=volume bank+index+word.length := by
  simp only [fields,volume_append,volume_cons,List.length_replicate,List.length_map,show volume []=0 from rfl]
  omega
theorem fields_clean (bank : List (List Symbol)) (index : Nat) (word : BitString) (hc : Clean bank) :
    Clean (fields bank index word) := by
  apply clean_append hc
  intro f hf s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide
theorem fields_frame (bank : List (List Symbol)) (index : Nat) (word : BitString) (left : List Symbol) :
    frame (fields bank index word) left=BinarySpan.frame word (RemoteUnaryAppend.innerFrame index (frame bank left)) := by
  rw [fields,MarkedTailIncrement.frame_append]
  simp only [frame,List.reverse_replicate,BinarySpan.frame,RemoteUnaryAppend.innerFrame]

def bankTail (depth : Nat) := seq machine (backward (depth+2))
def bankMachine (depth : Nat) := seq (rightMachine depth) (bankTail depth)
def runtime (bank : List (List Symbol)) (index written : Nat) := 2*volume bank+2*index+2*written+3*bank.length+12

theorem bank_run (bank : List (List Symbol)) (index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) (hc : Clean bank) :
    ∃ k, k≤runtime bank index word.length ∧
      steps (bankMachine bank.length) ⟨.running (bankMachine bank.length).start,
        tape bank (RemoteAdd.suffix index word (spare+2) right) left⟩ k=
          ⟨.halted .accept,tape (fields bank index word) (RemoteAdd.suffix 0 [] spare right) left⟩ := by
  have h0 := forward_run bank (RemoteAdd.suffix index word (spare+2) right) left hc
  obtain ⟨a,ha,h1⟩ := run index word spare (frame bank left) right
  obtain ⟨b,hb,h2⟩ := backward_run (fields bank index word) (RemoteAdd.suffix 0 [] spare right) left
    (fields_clean bank index word hc)
  rw [fields_length,fields_frame] at h2
  obtain ⟨c,hc',h3⟩ := seq_bounded_runs machine (backward (bank.length+2)) _ _ _ a b .accept h1 h2
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs (rightMachine bank.length) (bankTail bank.length) _ _ _
    (volume bank+bank.length+1) c .accept h0 h3
  rw [fields_volume,fields_length] at hb
  exact ⟨k,by simp only [runtime]; omega,ht⟩

def polynomial : Polynomial := [12,3]
theorem runtime_le (bank : List (List Symbol)) (index written limit : Nat)
    (h : volume bank+bank.length+index+written≤limit) : runtime bank index written≤polynomial.eval limit := by
  simp only [runtime,polynomial,Polynomial.eval]; omega

theorem bank_run_blank_tail (bank : List (List Symbol)) (index : Nat) (word : BitString)
    (left : List Symbol) (hc : Clean bank) :
    ∃ k, k≤runtime bank index word.length ∧ ∃ actual,
      steps (bankMachine bank.length) ⟨.running (bankMachine bank.length).start,
        tape bank (RemoteAdd.suffix index word 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (fields bank index word) (RemoteAdd.suffix 0 [] 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := bank_run bank index word 0 left [] hc
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (bankMachine bank.length)
    (MarkedFieldAccess.tape_blank_tail bank index word 2 left).symm ht
  exact ⟨k,hk,actual,ha,he⟩

end PNP.TM.FramedSourceSeal
