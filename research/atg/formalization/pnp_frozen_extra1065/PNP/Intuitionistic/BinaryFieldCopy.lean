import PNP.Intuitionistic.BitLiteralStream
import PNP.TM.UnaryFieldOutput

/-! Copy a binary source across a fixed number of unary fields and a retained
accumulator. Each source bit is temporarily marked, carried in finite control,
appended by the existing framed writer, and restored. Both frames survive.
Only the number of fields, never a field value or input length, selects a TM. -/
namespace PNP.Intuitionistic.SATArithmetic.BinaryFieldCopy

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity

def cursor (values : BitString) (fields : List Nat) (index : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  fromRight left (values.map bitToSymbol++ .mark::UnaryFieldOutput.data fields index word capacity right)

def branchSize (depth : Nat) : Nat := 1+(2+(UnaryFieldOutput.size 5 depth+3))
def writeBack (depth : Nat) (b : Bool) := seq (UnaryFieldOutput.across depth b) (BitLiteralStream.back b)
def seek (depth : Nat) (b : Bool) := seq BinarySpan.inward (writeBack depth b)
def branch (depth : Nat) (b : Bool) : TM (branchSize depth) := seq (BitLiteralStream.prepare b) (seek depth b)

theorem branch_run (b : Bool) (values : BitString) (fields : List Nat) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k+1≤2*fields.sum+4*fields.length+2*index+2*word.length+2*values.length+12 ∧
      steps (branch fields.length b) ⟨.running (branch fields.length b).start,
        cursor (b::values) fields index word (spare+1) left right⟩ k=
          ⟨.halted .accept,cursor values fields index (word++[b]) spare (bitToSymbol b::left) right⟩ := by
  let output := word++[b]
  have hr : steps (BitLiteralStream.restore b) ⟨.running (BitLiteralStream.restore b).start,
      BinarySpan.tape values (UnaryFieldOutput.data fields index output spare right) left⟩ 1=
        ⟨.halted .accept,cursor values fields index output spare (bitToSymbol b::left) right⟩ := by
    cases values <;> rfl
  obtain ⟨a,ha,ht⟩ := seq_bounded_runs BinarySpan.outward (BitLiteralStream.restore b) _ _ _
    (values.length+2) 1 .accept
    (BinarySpan.outward_run values (UnaryFieldOutput.data fields index output spare right) left) hr
  obtain ⟨w,hw,hu⟩ := UnaryFieldOutput.across_run fields b index word spare (BinarySpan.frame values left) right
  obtain ⟨c,hc,hv⟩ := seq_bounded_runs (UnaryFieldOutput.across fields.length b) (BitLiteralStream.back b)
    _ _ _ w a .accept hu ht
  obtain ⟨d,hd,hz⟩ := seq_bounded_runs BinarySpan.inward (writeBack fields.length b) _ _ _
    (values.length+2) c .accept
    (BinarySpan.inward_run values (UnaryFieldOutput.data fields index word (spare+1) right) left) hv
  have hp : steps (BitLiteralStream.prepare b) ⟨.running (BitLiteralStream.prepare b).start,
      cursor (b::values) fields index word (spare+1) left right⟩ 1=
        ⟨.halted .accept,BinarySpan.tape values (UnaryFieldOutput.data fields index word (spare+1) right) left⟩ := by
    cases b <;> rfl
  obtain ⟨k,hk,he⟩ := seq_bounded_runs (BitLiteralStream.prepare b) (seek fields.length b) _ _ _ 1 d .accept hp hz
  exact ⟨k,by omega,he⟩

def embed (depth : Nat) (b : Bool) (q : Fin (branchSize depth)) : Fin (2*branchSize depth+1) :=
  if b then ⟨branchSize depth+q.val,by omega⟩ else ⟨q.val,by omega⟩
def resume (depth : Nat) : HaltState → MachineState (2*branchSize depth+1)
  | .accept => .running ⟨2*branchSize depth,by omega⟩
  | .reject => .halted .reject
def machine (depth : Nat) : TM (2*branchSize depth+1) where
  start := ⟨2*branchSize depth,by omega⟩
  transition := fun q s =>
    if h : q.val<branchSize depth then
      let tr := (branch depth false).transition ⟨q.val,h⟩ s
      ⟨Subroutine.mapState (embed depth false) (resume depth) tr.nextState,tr.write,tr.move⟩
    else if h' : q.val<2*branchSize depth then
      let tr := (branch depth true).transition ⟨q.val-branchSize depth,by omega⟩ s
      ⟨Subroutine.mapState (embed depth true) (resume depth) tr.nextState,tr.write,tr.move⟩
    else match s with
      | .zero => ⟨.running (embed depth false (branch depth false).start),s,.stay⟩
      | .one => ⟨.running (embed depth true (branch depth true).start),s,.stay⟩
      | .mark => ⟨.halted .accept,s,.stay⟩
      | _ => ⟨.halted .reject,s,.stay⟩

theorem embedded_transition (depth : Nat) (b : Bool) (q : Fin (branchSize depth)) (s : Symbol) :
    (machine depth).transition (embed depth b q) s=
      ⟨Subroutine.mapState (embed depth b) (resume depth) ((branch depth b).transition q s).nextState,
        ((branch depth b).transition q s).write,((branch depth b).transition q s).move⟩ := by
  cases b
  · simp [machine,embed,q.isLt]
  · simp [machine,embed,show ¬branchSize depth+q.val<branchSize depth by omega,
      show branchSize depth+q.val<2*branchSize depth by omega]

theorem step_run (b : Bool) (values : BitString) (fields : List Nat) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤2*fields.sum+4*fields.length+2*index+2*word.length+2*values.length+12 ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        cursor (b::values) fields index word (spare+1) left right⟩ k=
          ⟨.running (machine fields.length).start,
            cursor values fields index (word++[b]) spare (bitToSymbol b::left) right⟩ := by
  obtain ⟨a,ha,ht⟩ := branch_run b values fields index word spare left right
  obtain ⟨t,hb,hu⟩ := Subroutine.bounded_run (branch fields.length b) (machine fields.length)
    (embed fields.length b) (resume fields.length) (embedded_transition fields.length b) _ _ _ .accept ht
  have hs : steps (machine fields.length) ⟨.running (machine fields.length).start,
      cursor (b::values) fields index word (spare+1) left right⟩ 1=
        ⟨.running (embed fields.length b (branch fields.length b).start),
          cursor (b::values) fields index word (spare+1) left right⟩ := by
    cases b <;>
      simp [steps,TM.step,machine,cursor,List.map_cons,fromRight,bitToSymbol,Tape.write,Tape.read,applyMove,
        show ¬2*branchSize fields.length<branchSize fields.length by omega]
  exact ⟨1+t,by omega,chain hs hu⟩

def runtime (fields : List Nat) (index count written : Nat) : Nat :=
  count*(2*fields.sum+4*fields.length+2*index+2*written+4*count+12)+1

theorem run_uniform (values : BitString) (fields : List Nat) (index : Nat) (word : BitString)
    (spare limit : Nat) (left right : List Symbol) (hl : word.length+values.length≤limit) :
    ∃ k, k≤values.length*(2*fields.sum+4*fields.length+2*index+2*limit+2*values.length+12)+1 ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        cursor values fields index word (values.length+spare) left right⟩ k=
          ⟨.halted .accept,UnaryFieldOutput.tape fields index (word++values) spare
            ((values.map bitToSymbol).reverse++left) right⟩ := by
  induction values generalizing word left with
  | nil =>
      refine ⟨1,by simp,?_⟩
      simp only [List.length_nil,List.map_nil,List.reverse_nil,List.nil_append,List.append_nil,Nat.zero_add]
      simp [steps,TM.step,machine,cursor,UnaryFieldOutput.tape,FramedSourceLoop.marked,fromRight,Tape.write,Tape.read,applyMove,
        show ¬2*branchSize fields.length<branchSize fields.length by omega]
  | cons b values ih =>
      obtain ⟨a,ha,ht⟩ := step_run b values fields index word (values.length+spare) left right
      obtain ⟨t,hb,hu⟩ := ih (word++[b]) (bitToSymbol b::left) (by
        simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢; omega)
      have hm := Nat.mul_le_mul_left values.length
        (show 2*fields.sum+4*fields.length+2*index+2*limit+2*values.length+12≤
          2*fields.sum+4*fields.length+2*index+2*limit+2*(values.length+1)+12 by omega)
      refine ⟨a+t,?_,?_⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      · simpa only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using chain ht hu

theorem run (values : BitString) (fields : List Nat) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime fields index values.length word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        cursor values fields index word (values.length+spare) left right⟩ k=
          ⟨.halted .accept,UnaryFieldOutput.tape fields index (word++values) spare
            ((values.map bitToSymbol).reverse++left) right⟩ := by
  obtain ⟨k,hk,ht⟩ := run_uniform values fields index word spare (word.length+values.length) left right (Nat.le_refl _)
  have he : 2*fields.sum+4*fields.length+2*index+2*(word.length+values.length)+2*values.length+12=
      2*fields.sum+4*fields.length+2*index+2*word.length+4*values.length+12 := by omega
  exact ⟨k,by simpa only [runtime,he] using hk,ht⟩

def polynomial : Polynomial := [1,12,4]

theorem runtime_le (fields : List Nat) (index count written limit : Nat)
    (h : fields.sum+fields.length+index+count+written≤limit) :
    runtime fields index count written≤polynomial.eval limit := by
  have hm := Nat.mul_le_mul (show count≤limit by omega)
    (show 2*fields.sum+4*fields.length+2*index+2*written+4*count+12≤4*limit+12 by omega)
  simp only [runtime,polynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_comm] at *
  omega

end PNP.Intuitionistic.SATArithmetic.BinaryFieldCopy
