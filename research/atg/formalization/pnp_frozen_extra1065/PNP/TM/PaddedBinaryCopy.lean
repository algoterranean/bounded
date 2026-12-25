import PNP.TM.MarkedFieldErase
import PNP.TM.ThreeIndexSetup
import PNP.TM.MarkedFieldAccess
import PNP.Intuitionistic.BitLiteralStream

/-! Copy a padded binary field across an arbitrary fixed marked bank. Each
bit is temporarily marked and restored. The controller stops at either the
first padding blank or the field delimiter, and returns to the source anchor.
The padding, intervening fields, accumulator and exterior frames survive. -/
namespace PNP.TM.PaddedBinaryCopy

open PNP.Strings PNP.Complexity Tape SegmentScan FramedOutput MarkedFieldOutput FixedFrameScan
open PNP.Intuitionistic.SATArithmetic

def span (values : BitString) (padding : Nat) := values.map bitToSymbol++List.replicate padding Symbol.blank
def cursor (values : BitString) (padding : Nat) (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :=
  fromRight left (span values padding++ .mark::data fields (RemoteAdd.suffix index word capacity right))
def branchSize (depth : Nat) := 1+(2+(UnaryFieldOutput.size 5 depth+3))
def back (b : Bool) := seq (leftMachine 1) (BitLiteralStream.restore b)
def writing (depth : Nat) (b : Bool) := seq (through (bit b) depth) (back b)
def seek (depth : Nat) (b : Bool) := seq (rightMachine 1) (writing depth b)
def branch (depth : Nat) (b : Bool) : TM (branchSize depth) := seq (BitLiteralStream.prepare b) (seek depth b)

theorem span_clean (values : BitString) (padding : Nat) : ∀ s∈span values padding, s≠.mark :=
  MarkedFieldErase.span_clean values padding

theorem branch_run (b : Bool) (values : BitString) (padding : Nat) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k+1≤2*volume fields+4*fields.length+2*index+2*word.length+2*values.length+2*padding+12 ∧
      steps (branch fields.length b) ⟨.running (branch fields.length b).start,
        cursor (b::values) padding fields index word (spare+1) left right⟩ k=
        ⟨.halted .accept,cursor values padding fields index (word++[b]) spare (bitToSymbol b::left) right⟩ := by
  let frame := (span values padding).reverse++ .mark::left
  have hr : steps (BitLiteralStream.restore b) ⟨.running (BitLiteralStream.restore b).start,
      tape [span values padding] (data fields (RemoteAdd.suffix index (word++[b]) spare right)) left⟩ 1=
      ⟨.halted .accept,cursor values padding fields index (word++[b]) spare (bitToSymbol b::left) right⟩ := by
    cases b <;> rfl
  have hi := inward_run (span values padding) (data fields (RemoteAdd.suffix index word (spare+1) right)) left
    (span_clean values padding)
  have ho := outward_run (span values padding) (data fields (RemoteAdd.suffix index (word++[b]) spare right)) left
    (span_clean values padding)
  obtain ⟨a,ha,ht⟩ := seq_bounded_runs (leftMachine 1) (BitLiteralStream.restore b) _ _ _
    ((span values padding).length+2) 1 .accept ho hr
  obtain ⟨w,hw,hu⟩ := through_run (bit b) fields _ _ frame (2*index+2*word.length+5) hc
    (bit_run b index word spare (MarkedFieldOutput.frame fields frame) right)
  obtain ⟨c,hc',hv⟩ := seq_bounded_runs (through (bit b) fields.length) (back b) _ _ _ w a .accept hu ht
  obtain ⟨d,hd,hz⟩ := seq_bounded_runs (rightMachine 1) (writing fields.length b) _ _ _
    ((span values padding).length+2) c .accept hi hv
  have hp : steps (BitLiteralStream.prepare b) ⟨.running (BitLiteralStream.prepare b).start,
      cursor (b::values) padding fields index word (spare+1) left right⟩ 1=
      ⟨.halted .accept,tape [span values padding] (data fields (RemoteAdd.suffix index word (spare+1) right)) left⟩ := by
    cases b <;> rfl
  obtain ⟨k,hk,he⟩ := seq_bounded_runs (BitLiteralStream.prepare b) (seek fields.length b) _ _ _ 1 d .accept hp hz
  refine ⟨k,?_,he⟩
  simp only [span,List.length_append,List.length_map,List.length_replicate] at ha hd
  omega

def embed (depth : Nat) (b : Bool) (q : Fin (branchSize depth)) : Fin (2*branchSize depth+1) :=
  if b then ⟨branchSize depth+q.val,by omega⟩ else ⟨q.val,by omega⟩
def resume (depth : Nat) : HaltState → MachineState (2*branchSize depth+1)
  | .accept => .running ⟨2*branchSize depth,by omega⟩
  | .reject => .halted .reject
def loop (depth : Nat) : TM (2*branchSize depth+1) where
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
      | .mark | .blank => ⟨.halted .accept,s,.stay⟩

theorem embedded_transition (depth : Nat) (b : Bool) (q : Fin (branchSize depth)) (s : Symbol) :
    (loop depth).transition (embed depth b q) s=
      ⟨Subroutine.mapState (embed depth b) (resume depth) ((branch depth b).transition q s).nextState,
        ((branch depth b).transition q s).write,((branch depth b).transition q s).move⟩ := by
  cases b
  · simp [loop,embed,q.isLt]
  · simp [loop,embed,show ¬branchSize depth+q.val<branchSize depth by omega,
      show branchSize depth+q.val<2*branchSize depth by omega]

theorem step_run (b : Bool) (values : BitString) (padding : Nat) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤2*volume fields+4*fields.length+2*index+2*word.length+2*values.length+2*padding+12 ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,
        cursor (b::values) padding fields index word (spare+1) left right⟩ k=
        ⟨.running (loop fields.length).start,
          cursor values padding fields index (word++[b]) spare (bitToSymbol b::left) right⟩ := by
  obtain ⟨a,ha,ht⟩ := branch_run b values padding fields index word spare left right hc
  obtain ⟨t,hb,hu⟩ := Subroutine.bounded_run (branch fields.length b) (loop fields.length)
    (embed fields.length b) (resume fields.length) (embedded_transition fields.length b) _ _ _ .accept ht
  have hs : steps (loop fields.length) ⟨.running (loop fields.length).start,
      cursor (b::values) padding fields index word (spare+1) left right⟩ 1=
      ⟨.running (embed fields.length b (branch fields.length b).start),
        cursor (b::values) padding fields index word (spare+1) left right⟩ := by
    cases b <;>
      simp [steps,TM.step,loop,cursor,span,List.map_cons,fromRight,bitToSymbol,Tape.write,Tape.read,applyMove,
        show ¬2*branchSize fields.length<branchSize fields.length by omega]
  exact ⟨1+t,by omega,chain hs hu⟩

def loopRuntime (fields : List (List Symbol)) (padding index count written : Nat) :=
  count*(2*volume fields+4*fields.length+2*index+2*written+4*count+2*padding+12)+1

theorem loop_run_uniform (values : BitString) (padding : Nat) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare limit : Nat) (left right : List Symbol)
    (hc : Clean fields) (hl : word.length+values.length≤limit) :
    ∃ k, k≤values.length*(2*volume fields+4*fields.length+2*index+2*limit+2*values.length+2*padding+12)+1 ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,
        cursor values padding fields index word (values.length+spare) left right⟩ k=
        ⟨.halted .accept,cursor [] padding fields index (word++values) spare ((values.map bitToSymbol).reverse++left) right⟩ := by
  induction values generalizing word left with
  | nil =>
      refine ⟨1,by simp,?_⟩
      cases padding <;>
        simp [steps,TM.step,loop,cursor,span,List.replicate_succ,fromRight,Tape.write,Tape.read,applyMove,
          show ¬2*branchSize fields.length<branchSize fields.length by omega]
  | cons b values ih =>
      obtain ⟨a,ha,ht⟩ := step_run b values padding fields index word (values.length+spare) left right hc
      obtain ⟨t,hb,hu⟩ := ih (word++[b]) (bitToSymbol b::left) (by
        simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢; omega)
      have hm := Nat.mul_le_mul_left values.length
        (show 2*volume fields+4*fields.length+2*index+2*limit+2*values.length+2*padding+12≤
          2*volume fields+4*fields.length+2*index+2*limit+2*(values.length+1)+2*padding+12 by omega)
      refine ⟨a+t,?_,?_⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
      · simpa only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using chain ht hu

theorem loop_run (values : BitString) (padding : Nat) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤loopRuntime fields padding index values.length word.length ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,
        cursor values padding fields index word (values.length+spare) left right⟩ k=
        ⟨.halted .accept,cursor [] padding fields index (word++values) spare ((values.map bitToSymbol).reverse++left) right⟩ := by
  obtain ⟨k,hk,ht⟩ := loop_run_uniform values padding fields index word spare (word.length+values.length) left right hc (Nat.le_refl _)
  have he : 2*volume fields+4*fields.length+2*index+2*(word.length+values.length)+2*values.length+2*padding+12=
      2*volume fields+4*fields.length+2*index+2*word.length+4*values.length+2*padding+12 := by omega
  exact ⟨k,by simpa only [loopRuntime,he] using hk,ht⟩

def rewind : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark | 0,.blank => ⟨.running 1,s,.left⟩
    | 1,.zero | 1,.one => ⟨.running 1,s,.left⟩
    | 1,.mark => ⟨.halted .accept,s,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem rewind_run (values : BitString) (padding : Nat) (rest left : List Symbol) :
    steps rewind ⟨.running rewind.start,fromRight ((values.map bitToSymbol).reverse++ .mark::left)
      (List.replicate padding .blank++ .mark::rest)⟩ (values.length+2)=
      ⟨.halted .accept,tape [span values padding] rest left⟩ := by
  have h0 : steps rewind ⟨.running rewind.start,fromRight ((values.map bitToSymbol).reverse++ .mark::left)
      (List.replicate padding .blank++ .mark::rest)⟩ 1=
      ⟨.running 1,fromLeft ((values.map bitToSymbol).reverse++ .mark::left) (List.replicate padding .blank++ .mark::rest)⟩ := by
    cases padding with
    | zero => exact step_left rewind 0 .mark .mark (.running 1) _ _ rfl
    | succ padding => exact step_left rewind 0 .blank .blank (.running 1) _ _ rfl
  have h1 := scan_bits_left rewind 1 values (.mark::left) (List.replicate padding .blank++ .mark::rest)
    (by intro b; cases b <;> rfl)
  have h2 : steps rewind ⟨.running 1,fromLeft (.mark::left)
      (values.map bitToSymbol++(List.replicate padding .blank++ .mark::rest))⟩ 1=
      ⟨.halted .accept,tape [span values padding] rest left⟩ := by
    simp only [span,tape,data,FramedSourceLoop.marked,List.append_assoc]; rfl
  simpa only [show 1+(values.length+1)=values.length+2 by omega] using chain h0 (chain h1 h2)

def machine (depth : Nat) := seq ThreeIndexSetup.exit (seq (loop depth) rewind)
def runtime (fields : List (List Symbol)) (padding index count written : Nat) :=
  loopRuntime fields padding index count written+count+3

theorem run (values : BitString) (padding : Nat) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤runtime fields padding index values.length word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape (span values padding::fields) (RemoteAdd.suffix index word (values.length+spare) right) left⟩ k=
        ⟨.halted .accept,tape (span values padding::fields) (RemoteAdd.suffix index (word++values) spare right) left⟩ := by
  have h0 := ThreeIndexSetup.exit_run (span values padding++ .mark::data fields (RemoteAdd.suffix index word (values.length+spare) right)) left
  obtain ⟨a,ha,ht⟩ := loop_run values padding fields index word spare (.mark::left) right hc
  have h1 := rewind_run values padding (data fields (RemoteAdd.suffix index (word++values) spare right)) left
  obtain ⟨b,hb,hu⟩ := seq_bounded_runs (loop fields.length) rewind _ _ _ a (values.length+2) .accept ht h1
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ThreeIndexSetup.exit (seq (loop fields.length) rewind) _ _ _ 1 b .accept h0 hu
  exact ⟨k,by simp only [runtime]; omega,hr⟩

def polynomial : Polynomial := [4,13,4]
theorem runtime_le (fields : List (List Symbol)) (padding index count written limit : Nat)
    (h : volume fields+fields.length+padding+index+count+written≤limit) :
    runtime fields padding index count written≤polynomial.eval limit := by
  have hm := Nat.mul_le_mul (show count≤limit by omega)
    (show 2*volume fields+4*fields.length+2*index+2*written+4*count+2*padding+12≤4*limit+12 by omega)
  simp only [runtime,loopRuntime,polynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_comm] at *
  omega

def bankMachine (before depth : Nat) := through (machine depth) before
def bankRuntime (before fields : List (List Symbol)) (padding index count written : Nat) :=
  runtime fields padding index count written+2*volume before+4*before.length

theorem bank_run (before fields : List (List Symbol)) (values : BitString) (padding index : Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) (hb : Clean before) (hc : Clean fields) :
    ∃ k, k≤bankRuntime before fields padding index values.length word.length ∧
      steps (bankMachine before.length fields.length) ⟨.running (bankMachine before.length fields.length).start,
        tape (before++span values padding::fields) (RemoteAdd.suffix index word (values.length+spare) right) left⟩ k=
        ⟨.halted .accept,tape (before++span values padding::fields) (RemoteAdd.suffix index (word++values) spare right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := run values padding fields index word spare (frame before left) right hc
  obtain ⟨k,hk,hr⟩ := through_run (machine fields.length) before _ _ left a hb ht
  refine ⟨k,by simp only [bankRuntime]; omega,?_⟩
  simpa only [tape,data_append] using hr

def bankPolynomial : Polynomial := [4,17,4]
theorem bankRuntime_le (before fields : List (List Symbol)) (padding index count written limit : Nat)
    (h : volume before+before.length+volume fields+fields.length+padding+index+count+written≤limit) :
    bankRuntime before fields padding index count written≤bankPolynomial.eval limit := by
  have hb := runtime_le fields padding index count written limit (by omega)
  simp only [bankRuntime,bankPolynomial,polynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add] at *
  omega

theorem bank_run_blank_tail (before fields : List (List Symbol)) (values : BitString) (padding index : Nat)
    (word : BitString) (left : List Symbol) (hb : Clean before) (hc : Clean fields) :
    ∃ k, k≤bankRuntime before fields padding index values.length word.length ∧ ∃ actual,
      steps (bankMachine before.length fields.length) ⟨.running (bankMachine before.length fields.length).start,
        tape (before++span values padding::fields) (RemoteAdd.suffix index word 0 []) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (before++span values padding::fields) (RemoteAdd.suffix index (word++values) 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := bank_run before fields values padding index word 0 left [] hb hc
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (bankMachine before.length fields.length)
    (MarkedFieldAccess.tape_blank_tail _ index word (values.length+0) left).symm ht
  exact ⟨k,hk,actual,ha,he⟩

end PNP.TM.PaddedBinaryCopy
