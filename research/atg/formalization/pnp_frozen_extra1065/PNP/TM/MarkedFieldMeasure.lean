import PNP.TM.MarkedFieldAccess
import PNP.TM.FiniteDispatch
import PNP.TM.RepeatUntilReject
import PNP.TM.FramedAffine
import PNP.TM.Repeat

/-! Measure a fixed bank of arbitrary mark-free fields into its live unary
accumulator. Blank cells inside a field are counted and preserved. The field
count is compiled; every field length is read from the actual tape. -/
namespace PNP.TM.MarkedFieldMeasure

open PNP.Strings PNP.Complexity Tape SegmentScan FramedOutput
open MarkedFieldOutput FixedFrameScan

def cursor (values : List Symbol) (fields : List (List Symbol)) (index : Nat)
    (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  fromRight left (values ++ .mark :: data fields (RemoteAdd.suffix index word capacity right))

def prepare (symbol : Symbol) : TM 1 where
  start := 0
  transition := fun _ s => if s=symbol then ⟨.halted .accept,.mark,.stay⟩
    else ⟨.halted .reject,s,.stay⟩
def restore (symbol : Symbol) : TM 1 where
  start := 0
  transition := fun _ s => if s=.mark then ⟨.halted .accept,symbol,.right⟩
    else ⟨.halted .reject,s,.stay⟩
def back (symbol : Symbol) := seq (leftMachine 1) (restore symbol)
def incrementBack (depth : Nat) (symbol : Symbol) := seq (MarkedFieldCopy.body depth) (back symbol)
def seek (depth : Nat) (symbol : Symbol) := seq (rightMachine 1) (incrementBack depth symbol)
def branchSize (depth : Nat) := 1+(2+(UnaryFieldOutput.size 10 depth+3))
def branch (depth : Nat) (symbol : Symbol) : TM (branchSize depth) := seq (prepare symbol) (seek depth symbol)

theorem branch_run (symbol : Symbol) (values : List Symbol) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol)
    (hv : ∀ s ∈ values, s≠.mark) (hf : Clean fields) :
    ∃ k, k+2≤2*volume fields+4*fields.length+2*index+2*word.length+2*values.length+17 ∧
      steps (branch fields.length symbol) ⟨.running (branch fields.length symbol).start,
        cursor (symbol::values) fields index word (spare+2) left right⟩ k=
          ⟨.halted .accept,cursor values fields (index+1) word (spare+1) (symbol::left) right⟩ := by
  have hr : steps (restore symbol) ⟨.running (restore symbol).start,
      tape [values] (data fields (RemoteAdd.suffix (index+1) word (spare+1) right)) left⟩ 1=
        ⟨.halted .accept,cursor values fields (index+1) word (spare+1) (symbol::left) right⟩ := by
    cases values <;> rfl
  obtain ⟨a,ha,ht⟩ := seq_bounded_runs (leftMachine 1) (restore symbol) _ _ _
    (values.length+2) 1 .accept
    (outward_run values (data fields (RemoteAdd.suffix (index+1) word (spare+1) right)) left hv) hr
  obtain ⟨b,hb,hu⟩ := MarkedFieldCopy.body_run fields index word spare (values.reverse++ .mark::left) right hf
  obtain ⟨c,hc,hw⟩ := seq_bounded_runs (MarkedFieldCopy.body fields.length) (back symbol)
    _ _ _ b a .accept hu ht
  obtain ⟨d,hd,hx⟩ := seq_bounded_runs (rightMachine 1) (incrementBack fields.length symbol)
    _ _ _ (values.length+2) c .accept
    (inward_run values (data fields (RemoteAdd.suffix index word (spare+2) right)) left hv) hw
  have hp : steps (prepare symbol) ⟨.running (prepare symbol).start,
      cursor (symbol::values) fields index word (spare+2) left right⟩ 1=
        ⟨.halted .accept,tape [values] (data fields (RemoteAdd.suffix index word (spare+2) right)) left⟩ := by
    cases symbol <;> rfl
  obtain ⟨k,hk,he⟩ := seq_bounded_runs (prepare symbol) (seek fields.length symbol) _ _ _ 1 d .accept hp hx
  exact ⟨k,by omega,he⟩

def symbol (i : Fin 3) : Symbol := if i.val=0 then .blank else if i.val=1 then .zero else .one
def select : TM 4 where
  start := 0
  transition := fun q s => if q.val=0 then match s with
    | .blank => ⟨.running 1,s,.stay⟩
    | .zero => ⟨.running 2,s,.stay⟩
    | .one => ⟨.running 3,s,.stay⟩
    | .mark => ⟨.halted .reject,s,.stay⟩
  else ⟨.halted .reject,s,.stay⟩
def exits (q : Fin 4) : Option (Fin 3) := if h : q.val=0 then none else some ⟨q.val-1,by omega⟩
def branchBound (depth : Nat) (_i : Fin 3) : branchSize depth≤branchSize depth := Nat.le_refl _
def single (depth : Nat) : TM (4+branchSize depth*3) :=
  FiniteDispatch.machine select exits (fun i => branch depth (symbol i)) (branchBound depth)
def loop (depth : Nat) := RepeatUntilReject.machine (single depth)

theorem single_run (i : Fin 3) (values : List Symbol) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol)
    (hv : ∀ s ∈ values, s≠.mark) (hf : Clean fields) :
    ∃ k, k≤2*volume fields+4*fields.length+2*index+2*word.length+2*values.length+17 ∧
      steps (single fields.length) ⟨.running (single fields.length).start,
        cursor (symbol i::values) fields index word (spare+2) left right⟩ k=
          ⟨.halted .accept,cursor values fields (index+1) word (spare+1) (symbol i::left) right⟩ := by
  obtain ⟨a,ha,ht⟩ := branch_run (symbol i) values fields index word spare left right hv hf
  let q : Fin 4 := ⟨i.val+1,by omega⟩
  have he : exits q=some i := by simp [exits,q]
  obtain ⟨b,hb,hu⟩ := FiniteDispatch.exit_run select exits (fun j => branch fields.length (symbol j))
    (branchBound fields.length) q i he _ _ a .accept ht
  have hs : steps (single fields.length) ⟨.running (single fields.length).start,
      cursor (symbol i::values) fields index word (spare+2) left right⟩ 1=
        ⟨.running (FiniteDispatch.sourceState 4 3 (branchSize fields.length) q),
          cursor (symbol i::values) fields index word (spare+2) left right⟩ := by
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  exact ⟨1+b,by omega,chain hs hu⟩

theorem step_run (s : Symbol) (values : List Symbol) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol)
    (hs : s≠.mark) (hv : ∀ t ∈ values, t≠.mark) (hf : Clean fields) :
    ∃ k, k≤2*volume fields+4*fields.length+2*index+2*word.length+2*values.length+17 ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,
        cursor (s::values) fields index word (spare+2) left right⟩ k=
          ⟨.running (loop fields.length).start,cursor values fields (index+1) word (spare+1) (s::left) right⟩ := by
  have h : ∃ i : Fin 3, symbol i=s := by
    cases s with
    | blank => exact ⟨0,rfl⟩
    | zero => exact ⟨1,rfl⟩
    | one => exact ⟨2,rfl⟩
    | mark => exact False.elim (hs rfl)
  obtain ⟨i,rfl⟩ := h
  obtain ⟨a,ha,ht⟩ := single_run i values fields index word spare left right hv hf
  obtain ⟨k,hk,hu⟩ := RepeatUntilReject.next (single fields.length) _ _ a ht
  exact ⟨k,by omega,hu⟩

def loopRuntime (fields : List (List Symbol)) (index count written : Nat) :=
  count*(2*volume fields+4*fields.length+2*index+2*written+2*count+17)+1

theorem loop_run (values : List Symbol) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol)
    (hv : ∀ s ∈ values, s≠.mark) (hf : Clean fields) :
    ∃ k, k≤loopRuntime fields index values.length word.length ∧
      steps (loop fields.length) ⟨.running (loop fields.length).start,
        cursor values fields index word (values.length+spare+1) left right⟩ k=
          ⟨.halted .accept,tape fields (RemoteAdd.suffix (index+values.length) word (spare+1) right)
            (values.reverse++left)⟩ := by
  induction values generalizing index left with
  | nil =>
      refine ⟨1,by simp [loopRuntime],?_⟩
      simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.zero_add,Nat.add_zero]
      rfl
  | cons s values ih =>
      obtain ⟨a,ha,ht⟩ := step_run s values fields index word (values.length+spare) left right
        (hv s (List.mem_cons_self ..)) (fun t ht => hv t (List.mem_cons_of_mem s ht)) hf
      obtain ⟨b,hb,hu⟩ := ih (index+1) (s::left) (fun t ht => hv t (List.mem_cons_of_mem s ht))
      refine ⟨a+b,?_,?_⟩
      · simp only [loopRuntime,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at hb ⊢
        omega
      · simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using chain ht hu

def enter : TM 1 where
  start := 0
  transition := fun _ s => if s=.mark then ⟨.halted .accept,s,.right⟩ else ⟨.halted .reject,s,.stay⟩
def field (depth : Nat) := seq enter (loop depth)

theorem field_run (values : List Symbol) (fields : List (List Symbol))
    (index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol)
    (hv : ∀ s ∈ values, s≠.mark) (hf : Clean fields) :
    ∃ k, k≤loopRuntime fields index values.length word.length+1 ∧
      steps (field fields.length) ⟨.running (field fields.length).start,
        tape (values::fields) (RemoteAdd.suffix index word (values.length+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape fields (RemoteAdd.suffix (index+values.length) word (spare+1) right)
            (values.reverse++ .mark::left)⟩ := by
  have hs : steps enter ⟨.running enter.start,
      tape (values::fields) (RemoteAdd.suffix index word (values.length+spare+1) right) left⟩ 1=
        ⟨.halted .accept,cursor values fields index word (values.length+spare+1) (.mark::left) right⟩ := by
    cases values <;> rfl
  obtain ⟨a,ha,ht⟩ := loop_run values fields index word spare (.mark::left) right hv hf
  obtain ⟨k,hk,hu⟩ := seq_bounded_runs enter (loop fields.length) _ _ _ 1 a .accept hs ht
  exact ⟨k,by omega,hu⟩

def forwardSize : Nat → Nat
  | 0 => 1
  | depth+1 => (1+(4+branchSize depth*3))+forwardSize depth
def forward : (depth : Nat) → TM (forwardSize depth)
  | 0 => Repeat.done
  | depth+1 => seq (field depth) (forward depth)
def forwardRuntime : List (List Symbol) → Nat → Nat → Nat
  | [], _, _ => 1
  | values::fields, index, written =>
      loopRuntime fields index values.length written+1+
        forwardRuntime fields (index+values.length) written

theorem forward_run (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤forwardRuntime fields index word.length ∧
      steps (forward fields.length) ⟨.running (forward fields.length).start,
        tape fields (RemoteAdd.suffix index word (volume fields+spare+1) right) left⟩ k=
          ⟨.halted .accept,layout (index+volume fields) word (spare+1) (frame fields left) right⟩ := by
  induction fields generalizing index left with
  | nil =>
      refine ⟨1,Nat.le_refl _,?_⟩
      simp only [volume,List.map_nil,List.sum_nil,Nat.zero_add,Nat.add_zero]
      rfl
  | cons values fields ih =>
      have hf : Clean fields := fun f hf => hc f (List.mem_cons_of_mem values hf)
      obtain ⟨a,ha,ht⟩ := field_run values fields index word (volume fields+spare) left right
        (hc values (List.mem_cons_self ..)) hf
      obtain ⟨b,hb,hu⟩ := ih (index+values.length) (values.reverse++ .mark::left) hf
      obtain ⟨k,hk,hr⟩ := seq_bounded_runs (field fields.length) (forward fields.length)
        _ _ _ a b .accept ht hu
      exact ⟨k,by simp only [forwardRuntime]; omega,by
        simpa only [volume_cons,frame,Nat.add_assoc] using hr⟩

theorem forwardRuntime_le (fields : List (List Symbol)) (index written limit : Nat)
    (h : volume fields+fields.length+index+written≤limit) :
    forwardRuntime fields index written≤volume fields*(4*limit+17)+2*fields.length+1 := by
  induction fields generalizing index with
  | nil => simp [forwardRuntime,volume]
  | cons values fields ih =>
      have htail := ih (index+values.length) (by
        simp only [volume_cons,List.length_cons] at h; omega)
      have hmul := Nat.mul_le_mul_left values.length
        (show 2*volume fields+4*fields.length+2*index+2*written+2*values.length+17≤4*limit+17 by
          simp only [volume_cons,List.length_cons] at h; omega)
      simp only [forwardRuntime,loopRuntime,volume_cons,List.length_cons,Nat.add_mul]
      omega

def machine (depth : Nat) := seq (forward depth)
  (seq (FramedAffine.offsetMachine depth) (backward depth))
def footprint (fields : List (List Symbol)) := volume fields+fields.length
def runtime (fields : List (List Symbol)) (index written : Nat) :=
  forwardRuntime fields index written+
    FramedAffine.offsetRuntime fields.length (index+volume fields) written+
    (volume fields+2*fields.length+1)

theorem run (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤runtime fields index word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape fields (RemoteAdd.suffix index word (footprint fields+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape fields (RemoteAdd.suffix (index+footprint fields) word (spare+1) right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := forward_run fields index word (fields.length+spare) left right hc
  obtain ⟨b,hb,hu⟩ := FramedAffine.offset_run fields.length (index+volume fields) word spare (frame fields left) right
  obtain ⟨c,hc',hv⟩ := backward_run fields (RemoteAdd.suffix (index+volume fields+fields.length) word (spare+1) right) left hc
  obtain ⟨d,hd,hw⟩ := seq_bounded_runs (FramedAffine.offsetMachine fields.length) (backward fields.length)
    _ _ _ b c .accept hu hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (forward fields.length)
    (seq (FramedAffine.offsetMachine fields.length) (backward fields.length)) _ _ _ a d .accept ht hw
  exact ⟨k,by simp only [runtime]; omega,by simpa only [footprint,Nat.add_assoc] using hr⟩

def polynomial : Polynomial := [3,30,6]

theorem runtime_le (fields : List (List Symbol)) (index written limit : Nat)
    (h : footprint fields+index+written≤limit) :
    runtime fields index written≤polynomial.eval limit := by
  have hf := forwardRuntime_le fields index written limit h
  have hv := Nat.mul_le_mul_right (4*limit+17) (show volume fields≤limit by dsimp [footprint] at h; omega)
  have ho := Nat.mul_le_mul (show fields.length≤limit by dsimp [footprint] at h; omega)
    (show 2*(index+volume fields)+2*fields.length+2*written+9≤2*limit+9 by dsimp [footprint] at h; omega)
  have hf' : forwardRuntime fields index written≤limit*(4*limit+17)+2*fields.length+1 := by omega
  have ho' : FramedAffine.offsetRuntime fields.length (index+volume fields) written≤limit*(2*limit+9)+1 := by
    simp only [FramedAffine.offsetRuntime]; omega
  have he4 : limit*(4*limit+17)=4*(limit*limit)+17*limit := by
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]
  have he2 : limit*(2*limit+9)=2*(limit*limit)+9*limit := by
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]
  have hp : polynomial.eval limit=6*(limit*limit)+30*limit+3 := by
    simp [polynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.mul_assoc,Nat.add_comm]
  rw [he4] at hf'
  rw [he2] at ho'
  rw [hp,runtime]
  dsimp [footprint] at h
  omega

theorem run_blank_tail (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (left : List Symbol) (hc : Clean fields) :
    ∃ k, k≤runtime fields index word.length ∧ ∃ actual,
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape fields (RemoteAdd.suffix index word 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape fields (RemoteAdd.suffix (index+footprint fields) word 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run fields index word 0 left [] hc
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (machine fields.length)
    (MarkedFieldAccess.tape_blank_tail fields index word (footprint fields+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

end PNP.TM.MarkedFieldMeasure
