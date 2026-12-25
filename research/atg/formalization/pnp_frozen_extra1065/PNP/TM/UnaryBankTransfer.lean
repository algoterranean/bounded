import PNP.TM.UnaryBankIncrement
import PNP.TM.FramedDecrement
import PNP.TM.WithCleanup
import PNP.TM.RepeatUntilReject

/-! Move the live unary accumulator into the first field of a fixed-depth
unary bank. Intermediate fields, binary output and both exterior frames are
preserved. A guarded decrement supplies the loop boundary; the ordinary
framed decrement itself accepts zero and cannot serve as that guard. -/
namespace PNP.TM.UnaryBankTransfer

open PNP.Strings PNP.Complexity Tape FramedOutput UnaryFieldOutput FixedFrameScan

def positive : TM 4 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,s,.right⟩
    | 1,.one => ⟨.running 2,s,.left⟩
    | 1,.mark => ⟨.running 3,s,.left⟩
    | 2,.mark => ⟨.halted .accept,s,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem positive_succ (index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps positive ⟨.running positive.start,layout (index+1) word capacity left right⟩ 3=
      ⟨.halted .accept,layout (index+1) word capacity left right⟩ := by
  simp only [layout,List.replicate_succ,List.cons_append]; rfl
theorem positive_zero (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps positive ⟨.running positive.start,layout 0 word capacity left right⟩ 3=
      ⟨.halted .reject,layout 0 word capacity left right⟩ := rfl

def take : TM 15 := seq positive FramedDecrement.machine
def returnAfter (depth : Nat) := WithCleanup.machine take (MarkedFieldOutput.backward (depth+1))
def seek (depth : Nat) := seq (rightMachine (depth+1)) (returnAfter depth)
def body (depth : Nat) := seq (seek depth) (UnaryBankIncrement.machine depth)
def machine (depth : Nat) := RepeatUntilReject.machine (body depth)

theorem take_succ (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤2*index+4*word.length+12 ∧
      steps take ⟨.running take.start,layout (index+1) word (spare+1) left right⟩ k=
        ⟨.halted .accept,layout index word (spare+2) left right⟩ := by
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs positive FramedDecrement.machine _ _ _ 3 (2*index+4*word.length+9) .accept
    (positive_succ index word (spare+1) left right) (FramedDecrement.run_succ index word spare left right)
  exact ⟨k,by omega,ht⟩
theorem take_zero (word : BitString) (capacity : Nat) (left right : List Symbol) :
    ∃ k, k≤3 ∧ steps take ⟨.running take.start,layout 0 word capacity left right⟩ k=
      ⟨.halted .reject,layout 0 word capacity left right⟩ :=
  seq_bounded_reject positive FramedDecrement.machine _ _ 3 (positive_zero word capacity left right)

def budget (count : Nat) (fields : List Nat) (index written : Nat) :=
  8*(count+fields.sum+fields.length+index+written)+40

theorem body_succ (count : Nat) (fields : List Nat) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤budget count fields (index+1) word.length ∧
      steps (body fields.length) ⟨.running (body fields.length).start,
        tape (count::fields) (index+1) word (spare+1) left right⟩ k=
          ⟨.halted .accept,tape ((count+1)::fields) index word (spare+1) left right⟩ := by
  let bank := MarkedFieldOutput.unary (count::fields)
  have hlen : bank.length=fields.length+1 := by simp [bank,MarkedFieldOutput.unary_length]
  have hvol : MarkedFieldOutput.volume bank=count+fields.sum := MarkedFieldOutput.unary_volume _
  have hclean := MarkedFieldOutput.unary_clean (count::fields)
  have hforward := MarkedFieldOutput.forward_run bank (RemoteAdd.suffix (index+1) word (spare+1) right) left hclean
  obtain ⟨a,ha,ht⟩ := take_succ index word spare (MarkedFieldOutput.frame bank left) right
  obtain ⟨b,hb,hu⟩ := MarkedFieldOutput.backward_run bank (RemoteAdd.suffix index word (spare+2) right) left hclean
  rw [hlen] at hforward hu
  obtain ⟨c,hc,hv⟩ := WithCleanup.run take (MarkedFieldOutput.backward (fields.length+1)) _ _ _ a b .accept ht hu
  obtain ⟨d,hd,hw⟩ := seq_bounded_runs (rightMachine (fields.length+1)) (returnAfter fields.length)
    _ _ _ (MarkedFieldOutput.volume bank+(fields.length+1)+1) c .accept hforward hv
  simp only [bank,MarkedFieldOutput.unary_tape] at hw
  obtain ⟨e,he,hx⟩ := UnaryBankIncrement.run count fields index word (spare+1) left right
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (seek fields.length) (UnaryBankIncrement.machine fields.length)
    _ _ _ d e .accept hw hx
  simp only [hvol,hlen] at hb hd
  exact ⟨k,by simp only [budget,UnaryBankIncrement.runtime] at *; omega,hr⟩

theorem body_zero (count : Nat) (fields : List Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    ∃ k, k≤budget count fields 0 word.length ∧
      steps (body fields.length) ⟨.running (body fields.length).start,
        tape (count::fields) 0 word capacity left right⟩ k=
          ⟨.halted .reject,tape (count::fields) 0 word capacity left right⟩ := by
  let bank := MarkedFieldOutput.unary (count::fields)
  have hlen : bank.length=fields.length+1 := by simp [bank,MarkedFieldOutput.unary_length]
  have hvol : MarkedFieldOutput.volume bank=count+fields.sum := MarkedFieldOutput.unary_volume _
  have hclean := MarkedFieldOutput.unary_clean (count::fields)
  have hforward := MarkedFieldOutput.forward_run bank (RemoteAdd.suffix 0 word capacity right) left hclean
  obtain ⟨a,ha,ht⟩ := take_zero word capacity (MarkedFieldOutput.frame bank left) right
  obtain ⟨b,hb,hu⟩ := MarkedFieldOutput.backward_run bank (RemoteAdd.suffix 0 word capacity right) left hclean
  rw [hlen] at hforward hu
  obtain ⟨c,hc,hv⟩ := WithCleanup.run take (MarkedFieldOutput.backward (fields.length+1)) _ _ _ a b .reject ht hu
  obtain ⟨d,hd,hw⟩ := seq_bounded_runs (rightMachine (fields.length+1)) (returnAfter fields.length)
    _ _ _ (MarkedFieldOutput.volume bank+(fields.length+1)+1) c .reject hforward hv
  simp only [bank,MarkedFieldOutput.unary_tape] at hw
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject (seek fields.length) (UnaryBankIncrement.machine fields.length) _ _ d hw
  simp only [hvol,hlen] at hb hd
  exact ⟨k,by simp only [budget]; omega,hr⟩

def runtime (count : Nat) (fields : List Nat) (index written : Nat) :=
  (index+1)*budget count fields index written

theorem run (count : Nat) (fields : List Nat) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime count fields index word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape (count::fields) index word (spare+1) left right⟩ k=
          ⟨.halted .accept,tape ((count+index)::fields) 0 word (spare+1) left right⟩ := by
  induction index generalizing count with
  | zero =>
      obtain ⟨a,ha,ht⟩ := body_zero count fields word (spare+1) left right
      obtain ⟨k,hk,hu⟩ := RepeatUntilReject.stop (body fields.length) _ _ a ht
      exact ⟨k,by simpa only [runtime,Nat.zero_add,Nat.one_mul] using Nat.le_trans hk ha,
        by simpa only [Nat.add_zero] using hu⟩
  | succ index ih =>
      obtain ⟨a,ha,ht⟩ := body_succ count fields index word spare left right
      obtain ⟨b,hb,hu⟩ := RepeatUntilReject.next (body fields.length) _ _ a ht
      obtain ⟨c,hc,hv⟩ := ih (count+1)
      have he : budget (count+1) fields index word.length=budget count fields (index+1) word.length := by
        simp only [budget]; omega
      rw [runtime,he] at hc
      refine ⟨b+c,?_,?_⟩
      · rw [runtime,Nat.add_mul,Nat.one_mul]; omega
      · simpa only [Nat.add_assoc,Nat.add_comm 1 index] using chain hu hv

def polynomial : Polynomial := [40,48,8]
theorem runtime_le (count : Nat) (fields : List Nat) (index written limit : Nat)
    (h : count+fields.sum+fields.length+index+written≤limit) :
    runtime count fields index written≤polynomial.eval limit := by
  have hm := Nat.mul_le_mul (show index+1≤limit+1 by omega)
    (show budget count fields index written≤8*limit+40 by simp only [budget]; omega)
  have he : (limit+1)*(8*limit+40)=polynomial.eval limit := by
    rw [Nat.mul_comm 8 limit]
    simp only [polynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  rw [he] at hm
  exact hm

theorem run_blank_tail (count : Nat) (fields : List Nat) (index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k≤runtime count fields index word.length ∧ ∃ actual,
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape (count::fields) index word 0 left []⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape ((count+index)::fields) 0 word 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run count fields index word 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (machine fields.length)
    (tape_blank_tail (count::fields) index word 1 left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ _)⟩

end PNP.TM.UnaryBankTransfer
