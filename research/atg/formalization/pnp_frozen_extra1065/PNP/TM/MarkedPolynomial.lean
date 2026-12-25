import PNP.TM.MarkedFieldProduct
import PNP.TM.FramedAffine

/-! Compile a fixed polynomial to actual unary arithmetic on a marked bank.
The argument is read from one fixed unary field. Horner evaluation retains
its intermediate factors as appended fields; no input value changes the
finite control, and no high-level function is a machine instruction. -/
namespace PNP.TM.MarkedPolynomial

open PNP.Strings PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def offset (depth value : Nat) := through (FramedAffine.offsetMachine value) depth
def offsetRuntime (fields : List (List Symbol)) (value index written : Nat) :=
  FramedAffine.offsetRuntime value index written+2*volume fields+4*fields.length

theorem offset_run (fields : List (List Symbol)) (value index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤offsetRuntime fields value index word.length ∧
      steps (offset fields.length value) ⟨.running (offset fields.length value).start,
        tape fields (RemoteAdd.suffix index word (value+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape fields (RemoteAdd.suffix (index+value) word (spare+1) right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := FramedAffine.offset_run value index word spare (frame fields left) right
  obtain ⟨k,hk,hu⟩ := through_run (FramedAffine.offsetMachine value) fields _ _ left a hc ht
  exact ⟨k,by simp only [offsetRuntime]; omega,hu⟩

def offsetPolynomial (value : Nat) : Polynomial := Polynomial.add (FramedAffine.offsetPolynomial value) [0,4]
theorem offsetRuntime_le (fields : List (List Symbol)) (value index written limit : Nat)
    (h : volume fields+fields.length+index+written≤limit) :
    offsetRuntime fields value index written≤(offsetPolynomial value).eval limit := by
  have hb := FramedAffine.offsetRuntime_le value index written limit (by omega)
  rw [offsetPolynomial,Polynomial.eval_add]
  simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,offsetRuntime]
  omega

def stage (source : Fin depth) (value : Nat) :=
  seq (MarkedFieldProduct.machine source) (offset (depth+2) value)
def lifted (source : Fin depth) (extra : Nat) : Fin (depth+extra) := ⟨source.val,by omega⟩
def states {n : Nat} (_M : TM n) := n
def size (source : Fin depth) : Polynomial → Nat
  | [] => 1
  | value::p => size source p+states (stage (lifted source (2*p.length)) value)
def machine (source : Fin depth) : (p : Polynomial) → TM (size source p)
  | [] => Repeat.done
  | value::p => seq (machine source p) (stage (lifted source (2*p.length)) value)

def fields : Polynomial → List (List Symbol) → Nat → List (List Symbol)
  | [], bank, _ => bank
  | _::p, bank, argument => MarkedFieldProduct.prepared (fields p bank argument) (Polynomial.eval p argument) argument
def space : Polynomial → Nat → Nat
  | [], _ => 0
  | value::p, argument => space p argument+MarkedFieldProduct.space (Polynomial.eval p argument) argument+value
def runtime : Polynomial → List (List Symbol) → Nat → Nat → Nat → Nat
  | [], _, _, _, _ => 1
  | value::p, bank, source, argument, written => runtime p bank source argument written+
      MarkedFieldProduct.runtime (fields p bank argument) source (Polynomial.eval p argument) argument written+
      offsetRuntime (fields (value::p) bank argument) value (Polynomial.eval p argument*argument) written

theorem fields_length (p : Polynomial) (bank : List (List Symbol)) (argument : Nat) :
    (fields p bank argument).length=bank.length+2*p.length := by
  induction p with
  | nil => simp [fields]
  | cons value p ih =>
      simp only [fields,MarkedFieldProduct.prepared,List.length_append,List.length_cons,List.length_nil,
        MarkedFieldProduct.saved_length,List.length_cons,ih]
      omega

theorem fields_clean (p : Polynomial) (bank : List (List Symbol)) (argument : Nat) (hc : Clean bank) :
    Clean (fields p bank argument) := by
  induction p with
  | nil => exact hc
  | cons value p ih => exact MarkedFieldProduct.saved_clean _ argument (MarkedFieldProduct.saved_clean _ _ ih)

theorem fields_old (p : Polynomial) (bank : List (List Symbol)) (argument source : Nat) (hi : source<bank.length) :
    (fields p bank argument)[source]?=bank[source]? := by
  induction p with
  | nil => rfl
  | cons value p ih =>
      have hlen := fields_length p bank argument
      have hs : source<(MarkedFieldProduct.saved (fields p bank argument) (Polynomial.eval p argument)).length := by
        rw [MarkedFieldProduct.saved_length]; omega
      rw [fields,MarkedFieldProduct.prepared,List.getElem?_append_left hs,
        MarkedFieldProduct.saved,List.getElem?_append_left (by omega),ih]

def intermediates : Polynomial → Nat → List Nat
  | [], _ => []
  | _::p, argument => intermediates p argument++[Polynomial.eval p argument,argument]
theorem fields_eq (p : Polynomial) (bank : List (List Symbol)) (argument : Nat) :
    fields p bank argument=bank++unary (intermediates p argument) := by
  induction p with
  | nil => simp [fields,intermediates,unary]
  | cons value p ih =>
      simp only [fields,MarkedFieldProduct.prepared,MarkedFieldProduct.saved,ih,intermediates,
        unary,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
theorem intermediates_length (p : Polynomial) (argument : Nat) :
    (intermediates p argument).length=2*p.length := by
  induction p with
  | nil => rfl
  | cons value p ih =>
      simp only [intermediates,List.length_append,List.length_cons,List.length_nil,ih]; omega

theorem run (p : Polynomial) (bank : List (List Symbol)) (source : Fin depth) (argument : Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) (hlen : bank.length=depth)
    (hc : Clean bank) (hv : bank[source.val]?=some (List.replicate argument .one)) :
    ∃ k, k≤runtime p bank source.val argument word.length ∧
      steps (machine source p) ⟨.running (machine source p).start,
        tape bank (RemoteAdd.suffix 0 word (space p argument+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (fields p bank argument)
            (RemoteAdd.suffix (Polynomial.eval p argument) word (spare+1) right) left⟩ := by
  induction p generalizing spare with
  | nil => exact ⟨1,Nat.le_refl _,by simp only [space,Nat.zero_add]; rfl⟩
  | cons value p ih =>
      have hbank : (fields p bank argument).length=depth+2*p.length := by rw [fields_length,hlen]
      have hsource : (fields p bank argument)[(lifted source (2*p.length)).val]?=some (List.replicate argument .one) := by
        rw [show (lifted source (2*p.length)).val=source.val from rfl,fields_old p bank argument source.val (by omega)]; exact hv
      have hclean := fields_clean p bank argument hc
      obtain ⟨a,ha,ht⟩ := ih (MarkedFieldProduct.space (Polynomial.eval p argument) argument+value+spare)
      obtain ⟨b,hb,hu⟩ := MarkedFieldProduct.run_at (fields p bank argument) (lifted source (2*p.length)) (Polynomial.eval p argument) argument word
        (value+spare) left right hbank hclean hsource
      obtain ⟨c,hc',hw⟩ := offset_run (fields (value::p) bank argument) value (Polynomial.eval p argument*argument) word spare left right
        (fields_clean (value::p) bank argument hc)
      have houtput : (fields (value::p) bank argument).length=depth+2*p.length+2 := by
        rw [fields_length,hlen,List.length_cons]; omega
      rw [houtput] at hw
      obtain ⟨d,hd,hx⟩ := seq_bounded_runs (MarkedFieldProduct.machine (lifted source (2*p.length)))
        (offset (depth+2*p.length+2) value) _ _ _ b c .accept hu hw
      have hcap : space p argument+(MarkedFieldProduct.space (Polynomial.eval p argument) argument+value+spare)+1=
          space (value::p) argument+spare+1 := by simp only [space]; omega
      have hcap' : MarkedFieldProduct.space (Polynomial.eval p argument) argument+(value+spare)+1=
          MarkedFieldProduct.space (Polynomial.eval p argument) argument+value+spare+1 := by omega
      rw [hcap'] at hx
      obtain ⟨k,hk,hr⟩ := seq_bounded_runs (machine source p) (stage (lifted source (2*p.length)) value)
        _ _ _ a d .accept ht hx
      change b≤MarkedFieldProduct.runtime (fields p bank argument) source.val (Polynomial.eval p argument) argument word.length at hb
      rw [hcap] at hr
      exact ⟨k,by simp only [runtime]; omega,by
        simpa only [Polynomial.eval,Nat.mul_comm,Nat.add_comm] using hr⟩

theorem measure (p : Polynomial) (bank : List (List Symbol)) (argument : Nat) :
    volume (fields p bank argument)+(fields p bank argument).length+Polynomial.eval p argument=
      volume bank+bank.length+space p argument := by
  induction p with
  | nil => simp [fields,space,Polynomial.eval]
  | cons value p ih =>
      simp only [fields,MarkedFieldProduct.prepared,volume_append,volume_cons,List.length_replicate,
        show volume []=0 from rfl,Nat.add_zero,MarkedFieldProduct.saved_volume,List.length_append,
        List.length_cons,List.length_nil,MarkedFieldProduct.saved_length,space,Polynomial.eval,MarkedFieldProduct.space]
      rw [Nat.mul_comm argument (Polynomial.eval p argument)]
      omega

def growthPolynomial : Polynomial → Polynomial
  | [] => [0,1]
  | value::p => Polynomial.add [value] (Polynomial.compose MarkedFieldProduct.growthPolynomial (growthPolynomial p))
def polynomial : Polynomial → Polynomial
  | [] => [1]
  | value::p => Polynomial.add (polynomial p)
      (Polynomial.compose (Polynomial.add MarkedFieldProduct.polynomial
        (Polynomial.compose (offsetPolynomial value) MarkedFieldProduct.growthPolynomial)) (growthPolynomial p))

theorem bounds (p : Polynomial) (bank : List (List Symbol)) (source argument written limit : Nat)
    (hi : source<bank.length) (hv : bank[source]?=some (List.replicate argument .one))
    (h : volume bank+bank.length+written≤limit) :
    runtime p bank source argument written≤(polynomial p).eval limit ∧
      volume (fields p bank argument)+(fields p bank argument).length+Polynomial.eval p argument+written≤
        (growthPolynomial p).eval limit := by
  induction p with
  | nil => simpa only [runtime,fields,polynomial,growthPolynomial,Polynomial.eval,Nat.mul_zero,
      Nat.add_zero,Nat.zero_add,Nat.mul_one] using And.intro (Nat.le_refl 1) h
  | cons value p ih =>
      let src : Fin (fields p bank argument).length := ⟨source,by rw [fields_length]; omega⟩
      have hsource : (fields p bank argument)[src.val]?=some (List.replicate argument .one) := by
        rw [show src.val=source from rfl,fields_old p bank argument source hi]; exact hv
      obtain ⟨hm,_,hg⟩ := MarkedFieldProduct.bounds (fields p bank argument) src (Polynomial.eval p argument) argument written
        ((growthPolynomial p).eval limit) hsource ih.2
      have ho := offsetRuntime_le (fields (value::p) bank argument) value (Polynomial.eval p argument*argument) written
        (MarkedFieldProduct.growthPolynomial.eval ((growthPolynomial p).eval limit)) hg
      change MarkedFieldProduct.runtime (fields p bank argument) source (Polynomial.eval p argument) argument written≤_ at hm
      refine ⟨?_,?_⟩
      · have hs := Nat.add_le_add (Nat.add_le_add ih.1 hm) ho
        simpa only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval_compose,Nat.add_assoc] using hs
      · change volume (fields (value::p) bank argument)+(fields (value::p) bank argument).length+
          Polynomial.eval (value::p) argument+written≤_
        have he : (growthPolynomial (value::p)).eval limit=
            value+MarkedFieldProduct.growthPolynomial.eval ((growthPolynomial p).eval limit) := by
          rw [growthPolynomial,Polynomial.eval_add,Polynomial.eval_compose]
          simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero]
        rw [he,Polynomial.eval,Nat.mul_comm argument (Polynomial.eval p argument)]
        change volume (fields (value::p) bank argument)+(fields (value::p) bank argument).length+
          Polynomial.eval p argument*argument+written≤_ at hg
        omega

theorem space_le (p : Polynomial) (bank : List (List Symbol)) (source argument written limit : Nat)
    (hi : source<bank.length) (hv : bank[source]?=some (List.replicate argument .one))
    (h : volume bank+bank.length+written≤limit) :
    space p argument≤(growthPolynomial p).eval limit := by
  have hb := (bounds p bank source argument written limit hi hv h).2
  have hm := measure p bank argument
  omega

theorem output_bound (p q : Polynomial) (bank : List (List Symbol)) (source argument inputSize : Nat)
    (hi : source<bank.length) (hv : bank[source]?=some (List.replicate argument .one))
    (h : volume bank+bank.length≤q.eval inputSize) :
    volume (fields p bank argument)+(fields p bank argument).length+Polynomial.eval p argument≤
      (Polynomial.compose (growthPolynomial p) q).eval inputSize := by
  have hb := (bounds p bank source argument 0 (q.eval inputSize) hi hv (by simpa using h)).2
  rw [Polynomial.eval_compose]
  simpa only [Nat.add_zero] using hb

theorem run_blank_tail (p : Polynomial) (bank : List (List Symbol)) (source : Fin depth) (argument : Nat)
    (word : BitString) (left : List Symbol) (hlen : bank.length=depth)
    (hc : Clean bank) (hv : bank[source.val]?=some (List.replicate argument .one)) :
    ∃ k, k≤runtime p bank source.val argument word.length ∧ ∃ actual,
      steps (machine source p) ⟨.running (machine source p).start,
        tape bank (RemoteAdd.suffix 0 word 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (fields p bank argument) (RemoteAdd.suffix (p.eval argument) word 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run p bank source argument word 0 left [] hlen hc hv
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (machine source p)
    (MarkedFieldAccess.tape_blank_tail bank 0 word (space p argument+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

theorem unarySize_eq (count depth : Nat) : UnaryFieldOutput.size count depth=count+4*depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp only [UnaryFieldOutput.size,ih]; omega
theorem repeatSize_eq (count value : Nat) : Repeat.size count value=count*value+1 := by
  induction value with
  | zero => simp [Repeat.size]
  | succ value ih => simp only [Repeat.size,ih,Nat.mul_add,Nat.mul_one]; omega
theorem backwardSize_eq (depth : Nat) : backwardSize depth=2*depth+1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp only [backwardSize,ih]; omega

theorem stage_states (source : Fin depth) (value : Nat) : states (stage source value)=78+19*depth+10*value := by
  simp only [states,unarySize_eq,repeatSize_eq,backwardSize_eq,MarkedFieldProduct.lift]
  have hi := source.isLt
  omega

/-- A closed arithmetic state count avoids normalizing millions of nested
fixed repetitions merely to compare machine types. The machine is unchanged. -/
def compactSize (depth : Nat) : Polynomial → Nat
  | [] => 1
  | value::p => compactSize depth p+(78+19*(depth+2*p.length)+10*value)
theorem size_eq (source : Fin depth) (p : Polynomial) : size source p=compactSize depth p := by
  induction p with
  | nil => rfl
  | cons value p ih => rw [size,compactSize,stage_states,ih]

def compiled (source : Fin depth) (p : Polynomial) : TM (compactSize depth p) :=
  cast (congrArg TM (size_eq source p)) (machine source p)

theorem cast_run {n m : Nat} (h : n=m) (M : TM n) (input output : Tape) (k : Nat) (result : HaltState)
    (hr : steps M ⟨.running M.start,input⟩ k=⟨.halted result,output⟩) :
    steps (cast (congrArg TM h) M) ⟨.running (cast (congrArg TM h) M).start,input⟩ k=
      ⟨.halted result,output⟩ := by
  cases h
  exact hr

theorem compiled_run_blank_tail (p : Polynomial) (bank : List (List Symbol)) (source : Fin depth) (argument : Nat)
    (word : BitString) (left : List Symbol) (hlen : bank.length=depth)
    (hc : Clean bank) (hv : bank[source.val]?=some (List.replicate argument .one)) :
    ∃ k, k≤runtime p bank source.val argument word.length ∧ ∃ actual,
      steps (compiled source p) ⟨.running (compiled source p).start,
        tape bank (RemoteAdd.suffix 0 word 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (fields p bank argument) (RemoteAdd.suffix (p.eval argument) word 0 []) left) := by
  obtain ⟨k,hk,actual,ht,he⟩ := run_blank_tail p bank source argument word left hlen hc hv
  exact ⟨k,hk,actual,cast_run (size_eq source p) (machine source p) _ _ k .accept ht,he⟩

end PNP.TM.MarkedPolynomial
