import PNP.TM.UnaryBankTransfer
import PNP.TM.MarkedFieldErase
import PNP.TM.BinarySpan
import PNP.TM.MarkedFieldAccess

/-! Turn a distant unary capacity into actual blank workspace directly after
a binary source. The intervening unary bank and binary live output survive;
one empty placeholder delimiter is absorbed into the reservation. -/
namespace PNP.TM.SourceReservation

open PNP.Strings PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def source (word : BitString) (capacity : Nat) := word.map bitToSymbol++List.replicate capacity .blank
def inputFields (word : BitString) (fields : List Nat) := [word.map bitToSymbol]++unary (0::fields)
def outputFields (word : BitString) (fields : List Nat) (index : Nat) := [source word (index+1)]++unary fields
def finish : TM 4 := seq MarkedFieldErase.one (leftMachine 1)
def transfer (depth : Nat) := seq (UnaryBankTransfer.machine depth) finish
def machine (depth : Nat) := seq BinarySpan.inward (transfer depth)
def runtime (word : BitString) (fields : List Nat) (index written : Nat) :=
  UnaryBankTransfer.runtime 0 fields index written+2*word.length+2*index+7

theorem source_clean (word : BitString) (capacity : Nat) : ∀ s∈source word capacity, s≠.mark := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
    cases b <;> decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
    decide

theorem finish_run (word : BitString) (index : Nat) (rest left : List Symbol) :
    ∃ k, k≤word.length+2*index+5 ∧
      steps finish ⟨.running finish.start,tape [List.replicate index .one] rest (BinarySpan.frame word left)⟩ k=
        ⟨.halted .accept,tape [source word (index+1)] rest left⟩ := by
  have he := MarkedFieldErase.one_run (List.replicate index .one) rest (BinarySpan.frame word left) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide)
  rw [List.length_replicate] at he
  have hb := outward_run (source word (index+1)) rest left (source_clean word (index+1))
  have hframe : (source word (index+1)).reverse++ .mark::left=
      List.replicate (index+1) .blank++BinarySpan.frame word left := by
    simp only [source,List.reverse_append,List.reverse_replicate,List.append_assoc,BinarySpan.frame]
  rw [hframe] at hb
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs MarkedFieldErase.one (leftMachine 1) _ _ _
    (index+2) ((source word (index+1)).length+2) .accept he hb
  exact ⟨k,by simp only [source,List.length_append,List.length_map,List.length_replicate] at hk; omega,ht⟩

theorem run (word : BitString) (fields : List Nat) (index : Nat) (written : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime word fields index written.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape (inputFields word fields) (RemoteAdd.suffix index written (spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (outputFields word fields index) (RemoteAdd.suffix 0 written (spare+1) right) left⟩ := by
  have hin := BinarySpan.inward_run word (data (unary (0::fields)) (RemoteAdd.suffix index written (spare+1) right)) left
  obtain ⟨a,ha,ht⟩ := UnaryBankTransfer.run 0 fields index written spare (BinarySpan.frame word left) right
  simp only [Nat.zero_add] at ht
  obtain ⟨b,hb,hu⟩ := finish_run word index (data (unary fields) (RemoteAdd.suffix 0 written (spare+1) right)) left
  simp only [UnaryFieldOutput.tape,UnaryFieldOutput.data,←unary_data] at ht
  obtain ⟨c,hc,hv⟩ := seq_bounded_runs (UnaryBankTransfer.machine fields.length) finish _ _ _ a b .accept ht hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs BinarySpan.inward (transfer fields.length) _ _ _ (word.length+2) c .accept hin hv
  exact ⟨k,by simp only [runtime]; omega,by
    simpa only [inputFields,outputFields,tape,data_append,data,BinarySpan.tape] using hr⟩

def polynomial : Polynomial := Polynomial.add UnaryBankTransfer.polynomial [7,4]
theorem runtime_le (word : BitString) (fields : List Nat) (index written limit : Nat)
    (h : word.length+fields.sum+fields.length+index+written≤limit) :
    runtime word fields index written≤polynomial.eval limit := by
  have hb := UnaryBankTransfer.runtime_le 0 fields index written limit (by omega)
  rw [runtime,polynomial,Polynomial.eval_add]
  simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero]; omega

theorem run_blank_tail (word : BitString) (fields : List Nat) (index : Nat) (written : BitString) (left : List Symbol) :
    ∃ k, k≤runtime word fields index written.length ∧ ∃ actual,
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape (inputFields word fields) (RemoteAdd.suffix index written 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (outputFields word fields index) (RemoteAdd.suffix 0 written 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run word fields index written 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (machine fields.length)
    (MarkedFieldAccess.tape_blank_tail _ _ _ 1 left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

def bankMachine (before depth : Nat) := through (machine depth) before
def bankRuntime (before : List (List Symbol)) (word : BitString) (fields : List Nat) (index written : Nat) :=
  runtime word fields index written+2*volume before+4*before.length

theorem bank_run (before : List (List Symbol)) (word : BitString) (fields : List Nat) (index : Nat) (written : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean before) :
    ∃ k, k≤bankRuntime before word fields index written.length ∧
      steps (bankMachine before.length fields.length) ⟨.running (bankMachine before.length fields.length).start,
        tape (before++inputFields word fields) (RemoteAdd.suffix index written (spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (before++outputFields word fields index) (RemoteAdd.suffix 0 written (spare+1) right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := run word fields index written spare (frame before left) right
  obtain ⟨k,hk,hu⟩ := through_run (machine fields.length) before _ _ left a hc ht
  exact ⟨k,by simp only [bankRuntime]; omega,by simpa only [tape,data_append] using hu⟩

def bankPolynomial : Polynomial := Polynomial.add polynomial [0,4]
theorem bankRuntime_le (before : List (List Symbol)) (word : BitString) (fields : List Nat) (index written limit : Nat)
    (h : volume before+before.length+word.length+fields.sum+fields.length+index+written≤limit) :
    bankRuntime before word fields index written≤bankPolynomial.eval limit := by
  have ht := runtime_le word fields index written limit (by omega)
  rw [bankRuntime,bankPolynomial,Polynomial.eval_add]
  simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add]; omega

theorem bank_run_blank_tail (before : List (List Symbol)) (word : BitString) (fields : List Nat) (index : Nat)
    (written : BitString) (left : List Symbol) (hc : Clean before) :
    ∃ k, k≤bankRuntime before word fields index written.length ∧ ∃ actual,
      steps (bankMachine before.length fields.length) ⟨.running (bankMachine before.length fields.length).start,
        tape (before++inputFields word fields) (RemoteAdd.suffix index written 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (before++outputFields word fields index) (RemoteAdd.suffix 0 written 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := bank_run before word fields index written 0 left [] hc
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (bankMachine before.length fields.length)
    (MarkedFieldAccess.tape_blank_tail _ _ _ 1 left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

theorem input_measure (word : BitString) (fields : List Nat) :
    volume (inputFields word fields)+(inputFields word fields).length=word.length+fields.sum+fields.length+2 := by
  simp only [inputFields,volume_append,volume_cons,List.length_map,show volume []=0 from rfl,unary_volume,
    unary_length,List.sum_cons,List.length_append,List.length_cons,List.length_nil]; omega
theorem output_measure (word : BitString) (fields : List Nat) (index : Nat) :
    volume (outputFields word fields index)+(outputFields word fields index).length=
      volume (inputFields word fields)+(inputFields word fields).length+index := by
  rw [input_measure]
  simp only [outputFields,volume_append,volume_cons,source,List.length_append,List.length_map,List.length_replicate,
    show volume []=0 from rfl,unary_volume,unary_length,List.length_cons,List.length_nil]; omega

end PNP.TM.SourceReservation
