import PNP.Intuitionistic.TransitionHeadStep
import PNP.Intuitionistic.TransitionHeadReset

/-! Tape-controlled enumeration of every head position. Each head emits
all running and synthetic halted alternatives. The final strict boundary
rejection terminates cleanly; a separate final reset reclaims head cells. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHeadLoop

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource

def Sequential (width start : Nat) : List Nat → Prop
  | [] => start=width
  | head::heads => head=start ∧ Sequential width (start+1) heads

theorem sequential_length (heads : List Nat) (width start : Nat) (hs : Sequential width start heads) : start+heads.length=width := by
  induction heads generalizing start with
  | nil => simpa only [List.length_nil,Nat.add_zero] using hs
  | cons head heads ih =>
    have ht := ih (start+1) hs.2
    simp only [List.length_cons]; omega

theorem sequential_of_get (heads : List Nat) (width start : Nat) (hlen : start+heads.length=width)
    (hget : ∀ i (hi : i<heads.length), heads[i]'hi=start+i) : Sequential width start heads := by
  induction heads generalizing start with
  | nil => simpa only [List.length_nil,Nat.add_zero] using hlen
  | cons head heads ih =>
    refine ⟨?_,ih (start+1) (by simp only [List.length_cons] at hlen; omega) ?_⟩
    · have h := hget 0 (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_zero,Nat.add_zero] using h
    · intro i hi
      have h := hget (i+1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h; omega

theorem sequential_range (width : Nat) : Sequential width 0 (List.range width) := by
  apply sequential_of_get
  · simp only [List.length_range,Nat.zero_add]
  · intro i hi; simp only [List.getElem_range,Nat.zero_add]

theorem sequential_drop (width start : Nat) (hs : start≤width) : Sequential width start ((List.range width).drop start) := by
  apply sequential_of_get
  · simp only [List.length_drop,List.length_range]; omega
  · intro i hi; simp only [List.getElem_drop,List.getElem_range]

theorem sequential_members (heads : List Nat) (width start : Nat) (hs : Sequential width start heads) :
    ∀ head∈heads, head<width := by
  induction heads generalizing start with
  | nil => intro head h; cases h
  | cons head heads ih =>
    have hlen := sequential_length heads width (start+1) hs.2
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq,hs.1]; omega
    · exact ih (start+1) hs.2 q hq

def bits (M : EffNTM n) (old next width : Nat) : List Nat → BitString
  | [] => []
  | head::heads => TransitionHeadSource.bits M old next width head++bits M old next width heads
def growth (M : EffNTM n) (old next width : Nat) : List Nat → Nat
  | [] => 0
  | head::heads => TransitionHeadSource.growth M old next width head+growth M old next width heads
def required (M : EffNTM n) (old next width : Nat) : List Nat → Nat
  | [] => 0
  | head::heads => TransitionHeadStep.required M old next width head+required M old next width heads
def consumed (M : EffNTM n) (old next width : Nat) (heads : List Nat) := (bits M old next width heads).length+heads.length

theorem head_consumed (M : EffNTM n) (old next width head : Nat) :
    (TransitionHeadSource.bits M old next width head).length+1≤TransitionHeadStep.required M old next width head := by
  have h := TransitionHeadStep.bits_le M old next width head
  have hm := Nat.le_max_right (width+1) (TransitionHeadSource.required M old next width head+1)
  exact Nat.le_trans (by omega) hm

theorem consumed_le (M : EffNTM n) (old next width : Nat) (heads : List Nat) :
    consumed M old next width heads≤required M old next width heads := by
  induction heads with
  | nil => exact Nat.le_refl _
  | cons head heads ih =>
    have h := head_consumed M old next width head
    simp only [consumed,bits,required,List.length_append,List.length_cons] at *; omega

theorem source (M : EffNTM n) (old next width : Nat) (heads : List Nat) :
    bits M old next width heads=CNFEncoding.clauses (heads.flatMap (TransitionHeadSource.alternatives M old next width)) := by
  induction heads with
  | nil => rfl
  | cons head heads ih =>
    rw [bits,List.flatMap_cons,CNFEncoding.clauses_append,TransitionHeadSource.source,ih]

theorem all_source (M : EffNTM n) (old next width : Nat) :
    bits M old next width (List.range width)=CNFEncoding.clauses (TableauStep.choices M old next width) := source M old next width _

def commonSize (M : EffNTM n) (old next width : Nat) (after : BitString) :=
  TransitionStateLoop.commonSize M old next width width after

theorem head_size (M : EffNTM n) (old next width head : Nat) (after : BitString) (hh : head≤width) :
    TransitionStateLoop.commonSize M old next width head after≤commonSize M old next width after := by
  simp only [commonSize,TransitionStateLoop.commonSize]; omega
theorem width_le (M : EffNTM n) (old next width : Nat) (after : BitString) : width≤commonSize M old next width after := by
  simp only [commonSize,TransitionStateLoop.commonSize]; omega
theorem guard_size (M : EffNTM n) (old next width head : Nat) (after word : BitString)
    (gap capacity limit : Nat) (hh : head≤width)
    (hn : commonSize M old next width after+gap+word.length+capacity≤limit) :
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+gap+
      2*(TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width head 0)).sum+word.length+7≤2*limit := by
  have ha := TransitionHeadStep.context_size M old next width head after
  have hb := head_size M old next width head after hh
  omega

def machine : TM 110995 := RepeatUntilReject.machine TransitionHeadStep.machine
def stepPolynomial : Polynomial := Polynomial.add TransitionHeadStep.polynomial
  (Polynomial.compose TransitionHeadGuard.polynomial [0,2])
def polynomial : Polynomial := Polynomial.mul [1,1] stepPolynomial
def measure (M : EffNTM n) (old next width : Nat) (heads : List Nat) (after word : BitString) (gap capacity : Nat) :=
  commonSize M old next width after+growth M old next width heads+gap+word.length+capacity

theorem run (M : EffNTM n) (old next width start : Nat) (heads : List Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hs : Sequential width start heads) (hg : 9≤gap) (hc : required M old next width heads+width+1≤capacity)
    (hn : measure M old next width heads after word gap capacity≤limit) :
    ∃ k, k≤(heads.length+1)*stepPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width start 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width width 0 after (word++bits M old next width heads)
            (gap+growth M old next width heads) (capacity-consumed M old next width heads) right) := by
  induction heads generalizing start word gap capacity with
  | nil =>
    have hstart : start=width := hs
    subst start
    obtain ⟨a,ha,ht⟩ := TransitionHeadStep.invalid (TransitionStateLoop.registers old next n width width 0)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right
      (by simpa only [required,Nat.zero_add] using hc) (Nat.le_refl width)
    have hbound := TransitionHeadGuard.runtime_le (TransitionStateLoop.registers old next n width width 0)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap (2*limit)
      (guard_size M old next width width after word gap capacity limit (Nat.le_refl width) (by
        simpa only [measure,growth,Nat.add_zero] using hn))
    obtain ⟨k,hk,hr⟩ := RepeatUntilReject.stop TransitionHeadStep.machine _ _ a ht
    refine ⟨k,?_,TransitionStateLoop.inputTape M old next width width 0 after word gap capacity right,hr,?_⟩
    · have hdouble : Polynomial.eval [0,2] limit=2*limit := by
        simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_comm]
      simp only [List.length_nil,Nat.zero_add,Nat.one_mul,stepPolynomial,Polynomial.eval_add,Polynomial.eval_compose,hdouble]
      omega
    · simpa only [bits,growth,consumed,List.length_nil,List.append_nil,Nat.add_zero,Nat.sub_zero] using
        Tape.TapeEquiv.refl (TransitionStateLoop.inputTape M old next width width 0 after word gap capacity right)
  | cons head heads ih =>
    obtain ⟨hh,hseq⟩ := hs
    subst start
    have hlen := sequential_length heads width (head+1) hseq
    have hhead : head<width := by omega
    have hcons := head_consumed M old next width head
    have hcap : TransitionHeadStep.required M old next width head≤capacity := by simp only [required] at hc; omega
    have hsize : TransitionHeadSource.measure M old next width head after word gap capacity≤limit := by
      have h := head_size M old next width head after (by omega)
      change TransitionStateLoop.commonSize M old next width head after+TransitionHeadSource.growth M old next width head+
        gap+word.length+capacity≤limit
      simp only [measure,growth] at hn; omega
    obtain ⟨a,ha,middle,ht,hphysical⟩ := TransitionHeadStep.run M old next width head after word gap capacity limit right hhead hg hcap hsize
    obtain ⟨b,hb,output,hu,heq⟩ := ih (head+1) (word++TransitionHeadSource.bits M old next width head)
      (gap+TransitionHeadSource.growth M old next width head) (capacity-(TransitionHeadSource.bits M old next width head).length-1)
      hseq (by omega) (by simp only [required] at hc; omega) (by
        simp only [measure,growth] at hn
        simp only [measure,List.length_append]; omega)
    obtain ⟨c,hcc,hgo⟩ := RepeatUntilReject.next TransitionHeadStep.machine _ _ a ht
    change steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width head 0 after word gap capacity right⟩ c=
      ⟨.running machine.start,middle⟩ at hgo
    obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv machine hphysical hu
    have hr : steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width head 0 after word gap capacity right⟩ (c+b)=
        ⟨.halted .accept,actual⟩ := by rw [steps_add,hgo]; exact hactual
    refine ⟨c+b,?_,actual,hr,?_⟩
    · have hp : TransitionHeadStep.polynomial.eval limit≤stepPolynomial.eval limit := by rw [stepPolynomial,Polynomial.eval_add]; omega
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hb ⊢; omega
    · have hout := hactualEq.trans heq
      have hcapEq : capacity-(TransitionHeadSource.bits M old next width head).length-1-consumed M old next width heads=
          capacity-consumed M old next width (head::heads) := by
        simp only [consumed,bits,List.length_append,List.length_cons]; omega
      rw [hcapEq] at hout
      simpa only [bits,growth,List.append_assoc,Nat.add_assoc] using hout

theorem run_polynomial (M : EffNTM n) (old next width start : Nat) (heads : List Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hs : Sequential width start heads) (hg : 9≤gap) (hc : required M old next width heads+width+1≤capacity)
    (hn : measure M old next width heads after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width start 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width width 0 after (word++bits M old next width heads)
            (gap+growth M old next width heads) (capacity-consumed M old next width heads) right) := by
  have hlen := sequential_length heads width start hs
  have hw := width_le M old next width after
  have hl : heads.length≤limit := by simp only [measure] at hn; omega
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width start heads after word gap capacity limit right hs hg hc hn
  refine ⟨k,?_,actual,ht,heq⟩
  have hbound := Nat.mul_le_mul_right (stepPolynomial.eval limit) (show heads.length+1≤1+limit by omega)
  rw [polynomial,Polynomial.eval_mul]
  have hp : Polynomial.eval [1,1] limit=1+limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  rw [hp]; omega

def headGrowth (limit : Nat) := limit*(4*(limit*limit)+4*limit)
def headResource (limit : Nat) := 996*(limit*(limit*limit))+12217*(limit*limit)+3985*limit+2542

theorem data_bounds (M : EffNTM n) (old next width : Nat) (heads : List Nat) (after : BitString) (limit : Nat)
    (hn : commonSize M old next width after≤limit) (hl : heads.length≤limit)
    (hm : ∀ head∈heads, head≤width) :
    growth M old next width heads≤limit*headGrowth limit ∧
      required M old next width heads+width+1≤limit*headResource limit+limit+1 := by
  have hw := width_le M old next width after
  have hstates := TransitionStateLoop.states_le M old next width width after
  change n≤commonSize M old next width after at hstates
  have hrow (head : Nat) (hh : head≤width) :
      TransitionHeadSource.growth M old next width head≤headGrowth limit ∧
      TransitionHeadStep.required M old next width head≤headResource limit := by
    have hsize := Nat.le_trans (head_size M old next width head after hh) hn
    have hg := (TransitionStateLoop.data_bounds M old next width head (List.finRange n) after limit hsize
      (by rw [List.length_finRange]; omega)).1
    change TransitionHeadSource.growth M old next width head≤headGrowth limit at hg
    have hr := TransitionHeadSource.required_bound M old next width head after limit hsize
    have hp : TransitionHeadSource.workspacePolynomial.eval limit=
        996*(limit*(limit*limit))+12217*(limit*limit)+3984*limit+2541 := by
      simp only [TransitionHeadSource.workspacePolynomial,TransitionStateLoop.workspacePolynomial,
        TransitionHaltStates.workspacePolynomial,Polynomial.eval_add,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
      simp only [Nat.mul_assoc,Nat.mul_comm]; omega
    rw [hp] at hr
    refine ⟨hg,?_⟩
    simp only [TransitionHeadStep.required,headResource]; omega
  have hsum (xs : List Nat) (hx : ∀ head∈xs, head≤width) :
      growth M old next width xs≤xs.length*headGrowth limit ∧ required M old next width xs≤xs.length*headResource limit := by
    induction xs with
    | nil => simp only [growth,required,List.length_nil,Nat.zero_mul,Nat.le_refl,and_self]
    | cons head heads ih =>
      obtain ⟨hg,hr⟩ := hrow head (hx head (List.mem_cons_self ..))
      have ht := ih (fun q hq => hx q (List.mem_cons_of_mem head hq))
      simp only [growth,required,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
  obtain ⟨hgs,hrs⟩ := hsum heads hm
  have hgm := Nat.mul_le_mul_right (headGrowth limit) hl
  have hrm := Nat.mul_le_mul_right (headResource limit) hl
  exact ⟨by omega,by omega⟩

def workspacePolynomial : Polynomial := [1,2543,3985,12217,996]

theorem required_bound (M : EffNTM n) (old next width : Nat) (heads : List Nat) (after : BitString) (limit : Nat)
    (hn : commonSize M old next width after≤limit) (hl : heads.length≤limit) (hm : ∀ head∈heads, head≤width) :
    required M old next width heads+width+1≤workspacePolynomial.eval limit := by
  have h := (data_bounds M old next width heads after limit hn hl hm).2
  have hp : workspacePolynomial.eval limit=limit*headResource limit+limit+1 := by
    simp only [workspacePolynomial,Polynomial.eval,headResource,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_comm]; omega
  rw [hp]; exact h

def preparedSize (M : EffNTM n) (old next width : Nat) (after word : BitString) (gap capacity : Nat) :=
  commonSize M old next width after+gap+word.length+capacity
def expansion : Polynomial := [0,1,0,4,4]
def preparedPolynomial : Polynomial := Polynomial.compose polynomial expansion

theorem expansion_eval (limit : Nat) : expansion.eval limit=limit+limit*headGrowth limit := by
  simp only [expansion,Polynomial.eval,headGrowth,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one]
  simp only [Nat.mul_assoc,Nat.mul_comm]; omega

theorem measure_le (M : EffNTM n) (old next width start : Nat) (heads : List Nat) (after word : BitString)
    (gap capacity limit : Nat) (hs : Sequential width start heads)
    (hn : preparedSize M old next width after word gap capacity≤limit) :
    measure M old next width heads after word gap capacity≤expansion.eval limit := by
  have hsize : commonSize M old next width after≤limit := by simp only [preparedSize] at hn; omega
  have hwidth := width_le M old next width after
  have hlen := sequential_length heads width start hs
  have hb := (data_bounds M old next width heads after limit hsize (by omega)
    (fun head hh => Nat.le_of_lt (sequential_members heads width start hs head hh))).1
  rw [expansion_eval]
  simp only [preparedSize] at hn
  simp only [measure]; omega

theorem run_prepared (M : EffNTM n) (old next width start : Nat) (heads : List Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hs : Sequential width start heads) (hg : 9≤gap) (hc : required M old next width heads+width+1≤capacity)
    (hn : preparedSize M old next width after word gap capacity≤limit) :
    ∃ k, k≤preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width start 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width width 0 after (word++bits M old next width heads)
            (gap+growth M old next width heads) (capacity-consumed M old next width heads) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run_polynomial M old next width start heads after word gap capacity (expansion.eval limit) right
    hs hg hc (measure_le M old next width start heads after word gap capacity limit hs hn)
  exact ⟨k,by simpa only [preparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

def complete : TM 111117 := seq machine TransitionHeadReset.machine
def completePolynomial : Polynomial := Polynomial.add polynomial TransitionHeadReset.polynomial
def completePreparedPolynomial : Polynomial := Polynomial.compose completePolynomial expansion

theorem complete_run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width (List.range width)+width+1≤capacity)
    (hn : measure M old next width (List.range width) after word gap capacity≤limit) :
    ∃ k, k≤completePolynomial.eval limit ∧ ∃ actual,
      steps complete ⟨.running complete.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width 0 0 after (word++bits M old next width (List.range width))
            (gap+growth M old next width (List.range width)) (capacity-(bits M old next width (List.range width)).length) right) := by
  obtain ⟨a,ha,middle,ht,heq⟩ := run_polynomial M old next width 0 (List.range width) after word gap capacity limit right
    (sequential_range width) hg hc hn
  have hcons := consumed_le M old next width (List.range width)
  have hcap : 1≤capacity-consumed M old next width (List.range width) := by omega
  let r := TransitionStateLoop.registers old next n width width 0
  obtain ⟨b,hb,hu⟩ := TransitionHeadReset.run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++bits M old next width (List.range width)) (gap+growth M old next width (List.range width))
    (capacity-consumed M old next width (List.range width)) 0 right rfl rfl hcap
  have hsize := TransitionHeadStep.context_size M old next width width after
  have hbound := TransitionHeadReset.runtime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++bits M old next width (List.range width)) (gap+growth M old next width (List.range width)) limit (by
      simp only [List.length_append] at hsize ⊢
      simp only [measure,commonSize] at hn
      simp only [consumed,List.length_range] at hcons hcap
      change _+_+(TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width width 0)).sum+_≤limit
      omega)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionHeadReset.machine heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs machine TransitionHeadReset.machine _ _ _ a b .accept ht hactual
  refine ⟨k,by rw [completePolynomial,Polynomial.eval_add]; omega,actual,hr,?_⟩
  have hfree : capacity-consumed M old next width (List.range width)+width=capacity-(bits M old next width (List.range width)).length := by
    simp only [consumed,List.length_range] at *; omega
  change Tape.TapeEquiv actual (TransitionStateLoop.inputTape M old next width 0 0 after
    (word++bits M old next width (List.range width)) (gap+growth M old next width (List.range width))
    (capacity-consumed M old next width (List.range width)+width) right) at hphysical
  rw [hfree] at hphysical
  exact hphysical

theorem complete_run_prepared (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width (List.range width)+width+1≤capacity)
    (hn : preparedSize M old next width after word gap capacity≤limit) :
    ∃ k, k≤completePreparedPolynomial.eval limit ∧ ∃ actual,
      steps complete ⟨.running complete.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width 0 0 after (word++bits M old next width (List.range width))
            (gap+growth M old next width (List.range width)) (capacity-(bits M old next width (List.range width)).length) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := complete_run M old next width after word gap capacity (expansion.eval limit) right hg hc
    (measure_le M old next width 0 (List.range width) after word gap capacity limit (sequential_range width) hn)
  exact ⟨k,by simpa only [completePreparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

end PNP.Intuitionistic.SATArithmetic.TransitionHeadLoop
