import PNP.Intuitionistic.TransitionStateStep
import PNP.TM.RepeatUntilReject

/-! Iterate the same guarded state body over consecutive running rows.
The terminating rejection is a clean strict state-bound failure. The loop
retains state n for the subsequent synthetic accepting-halt alternatives. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionStateLoop

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource

def registers (old next states width head state : Nat) : Registers :=
  ⟨old,next,states,width,head,state,0,0,0,0⟩
def inputTape (M : EffNTM n) (old next width head state : Nat) (after word : BitString)
    (gap capacity : Nat) (right : List Symbol) :=
  TransitionIndexSetup.inputTape (registers old next n width head state)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right

theorem typed_input (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) :
    inputTape M old next width head q.val after word gap capacity right =
      TransitionSymbolSource.inputTape M old next width q head 0 after word gap capacity right := rfl
theorem next_input (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) :
    TransitionStateStep.nextTape M old next width q head after word gap capacity right =
      inputTape M old next width head (q.val+1) after word gap capacity right := rfl

def Sequential (start : Nat) : List (Fin n) → Prop
  | [] => start=n
  | q::qs => q.val=start ∧ Sequential (start+1) qs

theorem sequential_length (qs : List (Fin n)) (start : Nat) (hs : Sequential start qs) : start+qs.length=n := by
  induction qs generalizing start with
  | nil => simpa only [List.length_nil,Nat.add_zero] using hs
  | cons q qs ih =>
    have ht := ih (start+1) hs.2
    simp only [List.length_cons]; omega

theorem sequential_of_get (qs : List (Fin n)) (start : Nat) (hlen : start+qs.length=n)
    (hget : ∀ i (hi : i<qs.length), (qs[i]'hi).val=start+i) : Sequential start qs := by
  induction qs generalizing start with
  | nil => simpa only [List.length_nil,Nat.add_zero] using hlen
  | cons q qs ih =>
    refine ⟨?_,ih (start+1) (by simp only [List.length_cons] at hlen; omega) ?_⟩
    · have h := hget 0 (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_zero,Nat.add_zero] using h
    · intro i hi
      have h := hget (i+1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h
      omega

theorem sequential_finRange (n : Nat) : Sequential 0 (List.finRange n) := by
  apply sequential_of_get
  · simp only [List.length_finRange,Nat.zero_add]
  · intro i hi; simp only [List.getElem_finRange,Nat.zero_add]; rfl

theorem sequential_drop (start n : Nat) (hs : start≤n) : Sequential start ((List.finRange n).drop start) := by
  apply sequential_of_get
  · simp only [List.length_drop,List.length_finRange]; omega
  · intro i hi; simp only [List.getElem_drop,List.getElem_finRange]; rfl

def bits (M : EffNTM n) (old next width head : Nat) : List (Fin n) → BitString
  | [] => []
  | q::qs => TransitionSymbolSource.bits M old next width q head++bits M old next width head qs
def growth (M : EffNTM n) (old next width head : Nat) : List (Fin n) → Nat
  | [] => 0
  | q::qs => TransitionSymbolSource.growth M old next width q head+growth M old next width head qs
def required (M : EffNTM n) (old next width head : Nat) : List (Fin n) → Nat
  | [] => 0
  | q::qs => TransitionStateStep.required M old next width q head+required M old next width head qs
def consumed (M : EffNTM n) (old next width head : Nat) (qs : List (Fin n)) :=
  (bits M old next width head qs).length+qs.length

theorem row_consumed (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) :
    (TransitionSymbolSource.bits M old next width q head).length+1 ≤ TransitionStateStep.required M old next width q head := by
  have h := TransitionSymbolSource.emitted_le M old next width q head 4
  change (TransitionSymbolSource.bits M old next width q head).length ≤ TransitionSymbolSource.reserved M old next width q head 4 at h
  have hmax := Nat.le_max_right (n+1) (TransitionSymbolSource.required M old next width q head+1)
  simp only [TransitionSymbolSource.required] at hmax
  exact Nat.le_trans (by omega) hmax

theorem consumed_le (M : EffNTM n) (old next width head : Nat) (qs : List (Fin n)) :
    consumed M old next width head qs ≤ required M old next width head qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have h := row_consumed M old next width q head
    simp only [consumed,bits,required,List.length_append,List.length_cons] at *
    omega

theorem source (M : EffNTM n) (old next width head : Nat) (qs : List (Fin n)) :
    bits M old next width head qs = CNFEncoding.clauses (qs.flatMap fun q =>
      TableauStep.symbols.flatMap (TransitionListSource.alternatives M old next width q head)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [bits,List.flatMap_cons,CNFEncoding.clauses_append,TransitionSymbolSource.source,ih]

def commonSize (M : EffNTM n) (old next width head : Nat) (after : BitString) :=
  old+next+n+width+head+3*n+(UniversalBoundedNP.encodeMachine ⟨n,M⟩).length+after.length+36

theorem row_size (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (after : BitString) :
    TransitionSymbolSource.sourceSize M old next width q head after ≤ commonSize M old next width head after := by
  have hq := q.isLt
  simp only [TransitionSymbolSource.sourceSize,TransitionSymbolSource.baseSize,
    TransitionListSource.preparedSize,TransitionListSource.masterSize,TransitionListSource.template,fields,
    TransitionPositionSource.before,ofTransition,Encoding.encodeMachineState,Encoding.encodeSymbol,
    List.sum_append_nat,List.sum_cons,List.sum_nil,List.length_nil,Encoding.encodeDir,commonSize]
  omega

theorem states_le (M : EffNTM n) (old next width head : Nat) (after : BitString) :
    n ≤ commonSize M old next width head after := by simp only [commonSize]; omega

theorem guard_size (M : EffNTM n) (old next width head state : Nat) (after word : BitString)
    (gap capacity limit : Nat) (hs : state≤n)
    (hn : commonSize M old next width head after+gap+word.length+capacity≤limit) :
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+gap+
      2*(TransitionDecodedCycle.context (registers old next n width head state)).sum+word.length+7≤2*limit := by
  simp only [commonSize] at hn
  simp only [List.length_append,TransitionDecodedCycle.context,registers,List.sum_cons,List.sum_nil]
  omega

def machine : TM 42931 := RepeatUntilReject.machine TransitionStateStep.machine
def stepPolynomial : Polynomial := Polynomial.add TransitionStateStep.polynomial
  (Polynomial.compose TransitionStateGuard.polynomial [0,2])
def polynomial : Polynomial := Polynomial.mul [1,1] stepPolynomial
def measure (M : EffNTM n) (old next width head : Nat) (qs : List (Fin n)) (after word : BitString)
    (gap capacity : Nat) :=
  commonSize M old next width head after+growth M old next width head qs+gap+word.length+capacity

theorem run (M : EffNTM n) (old next width head start : Nat) (qs : List (Fin n))
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hs : Sequential start qs) (hg : 9≤gap)
    (hc : required M old next width head qs+n+1≤capacity)
    (hn : measure M old next width head qs after word gap capacity≤limit) :
    ∃ k, k ≤ (qs.length+1)*stepPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width head start after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width head n after (word++bits M old next width head qs)
            (gap+growth M old next width head qs) (capacity-consumed M old next width head qs) right) := by
  induction qs generalizing start word gap capacity with
  | nil =>
    have hstart : start=n := hs
    subst start
    obtain ⟨a,ha,ht⟩ := TransitionStateStep.invalid (registers old next n width head n)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right
      (by simpa only [required,Nat.zero_add] using hc) (Nat.le_refl n)
    have hbound := TransitionStateGuard.runtime_le (registers old next n width head n)
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap (2*limit)
      (guard_size M old next width head n after word gap capacity limit (Nat.le_refl n) (by
        simpa only [measure,growth,Nat.add_zero] using hn))
    obtain ⟨k,hk,hr⟩ := RepeatUntilReject.stop TransitionStateStep.machine _ _ a ht
    refine ⟨k,?_,inputTape M old next width head n after word gap capacity right,hr,?_⟩
    · have hdouble : Polynomial.eval [0,2] limit=2*limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_comm]
      simp only [List.length_nil,Nat.zero_add,Nat.one_mul,stepPolynomial,Polynomial.eval_add,Polynomial.eval_compose,hdouble]
      omega
    · simpa only [bits,growth,consumed,List.length_nil,List.append_nil,Nat.add_zero,Nat.sub_zero] using
        Tape.TapeEquiv.refl (inputTape M old next width head n after word gap capacity right)
  | cons q qs ih =>
    obtain ⟨hq,hseq⟩ := hs
    subst start
    have hrow := row_consumed M old next width q head
    have hcap : TransitionStateStep.required M old next width q head≤capacity := by
      simp only [required] at hc; omega
    have hsize : TransitionSymbolSource.preparedSize M old next width q head after word gap capacity≤limit := by
      have h := row_size M old next width q head after
      simp only [TransitionSymbolSource.preparedSize]
      simp only [measure] at hn
      omega
    obtain ⟨a,ha,middle,ht,hphysical⟩ := TransitionStateStep.run M old next width q head after word gap capacity limit right hg hcap hsize
    rw [← typed_input] at ht
    rw [next_input] at hphysical
    obtain ⟨b,hb,output,hu,heq⟩ := ih (q.val+1) (word++TransitionSymbolSource.bits M old next width q head)
      (gap+TransitionSymbolSource.growth M old next width q head)
      (capacity-(TransitionSymbolSource.bits M old next width q head).length-1) hseq (by omega)
      (by simp only [required] at hc; omega) (by
        simp only [measure,growth] at hn
        simp only [measure,List.length_append]
        omega)
    obtain ⟨c,hcc,hgo⟩ := RepeatUntilReject.next TransitionStateStep.machine _ _ a ht
    change steps machine ⟨.running machine.start,inputTape M old next width head q.val after word gap capacity right⟩ c =
      ⟨.running machine.start,middle⟩ at hgo
    obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv machine hphysical hu
    have hr : steps machine ⟨.running machine.start,inputTape M old next width head q.val after word gap capacity right⟩ (c+b) =
        ⟨.halted .accept,actual⟩ := by rw [steps_add,hgo]; exact hactual
    refine ⟨c+b,?_,actual,hr,?_⟩
    · have hp : TransitionStateStep.polynomial.eval limit≤stepPolynomial.eval limit := by
        rw [stepPolynomial,Polynomial.eval_add]; omega
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hb ⊢
      omega
    · have hout := hactualEq.trans heq
      have hcapEq : capacity-(TransitionSymbolSource.bits M old next width q head).length-1-consumed M old next width head qs =
          capacity-consumed M old next width head (q::qs) := by
        simp only [consumed,bits,List.length_append,List.length_cons]
        omega
      rw [hcapEq] at hout
      simpa only [bits,growth,List.append_assoc,Nat.add_assoc] using hout

theorem run_polynomial (M : EffNTM n) (old next width head start : Nat) (qs : List (Fin n))
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hs : Sequential start qs) (hg : 9≤gap)
    (hc : required M old next width head qs+n+1≤capacity)
    (hn : measure M old next width head qs after word gap capacity≤limit) :
    ∃ k, k ≤ polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width head start after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width head n after (word++bits M old next width head qs)
            (gap+growth M old next width head qs) (capacity-consumed M old next width head qs) right) := by
  have hlen := sequential_length qs start hs
  have hn' := states_le M old next width head after
  have hl : qs.length≤limit := by simp only [measure] at hn; omega
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width head start qs after word gap capacity limit right hs hg hc hn
  refine ⟨k,?_,actual,ht,heq⟩
  have hbound := Nat.mul_le_mul_right (stepPolynomial.eval limit) (show qs.length+1≤1+limit by omega)
  rw [polynomial,Polynomial.eval_mul]
  have hp : Polynomial.eval [1,1] limit=1+limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  rw [hp]
  omega

theorem data_bounds (M : EffNTM n) (old next width head : Nat) (qs : List (Fin n)) (after : BitString) (limit : Nat)
    (hn : commonSize M old next width head after≤limit) (hl : qs.length≤limit) :
    growth M old next width head qs ≤ limit*(4*(limit*limit)+4*limit) ∧
      required M old next width head qs+n+1 ≤ limit*(996*(limit*limit)+12217*limit+7)+limit+1 := by
  have hstates := states_le M old next width head after
  have hrow (q : Fin n) :
      TransitionSymbolSource.growth M old next width q head≤4*(limit*limit)+4*limit ∧
      TransitionStateStep.required M old next width q head≤996*(limit*limit)+12217*limit+7 := by
    obtain ⟨hg,hr⟩ := TransitionSymbolSource.source_bounds M old next width q head after limit
      (Nat.le_trans (row_size M old next width q head after) hn)
    refine ⟨hg,?_⟩
    simp only [TransitionStateStep.required]
    omega
  have hsum : growth M old next width head qs≤qs.length*(4*(limit*limit)+4*limit) ∧
      required M old next width head qs≤qs.length*(996*(limit*limit)+12217*limit+7) := by
    induction qs with
    | nil => simp only [growth,required,List.length_nil,Nat.zero_mul,Nat.le_refl,and_self]
    | cons q qs ih =>
      obtain ⟨hg,hr⟩ := hrow q
      have ih := ih (by simp only [List.length_cons] at hl; omega)
      simp only [growth,required,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hg := Nat.mul_le_mul_right (4*(limit*limit)+4*limit) hl
  have hr := Nat.mul_le_mul_right (996*(limit*limit)+12217*limit+7) hl
  exact ⟨by omega,by omega⟩

def workspacePolynomial : Polynomial := [1,8,12217,996]

theorem required_bound (M : EffNTM n) (old next width head : Nat) (qs : List (Fin n)) (after : BitString) (limit : Nat)
    (hn : commonSize M old next width head after≤limit) (hl : qs.length≤limit) :
    required M old next width head qs+n+1 ≤ workspacePolynomial.eval limit := by
  have h := (data_bounds M old next width head qs after limit hn hl).2
  have hp : workspacePolynomial.eval limit=limit*(996*(limit*limit)+12217*limit+7)+limit+1 := by
    simp only [workspacePolynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_comm]
    omega
  rw [hp]
  exact h

def preparedSize (M : EffNTM n) (old next width head : Nat) (after word : BitString) (gap capacity : Nat) :=
  commonSize M old next width head after+gap+word.length+capacity
def preparedPolynomial : Polynomial := Polynomial.compose polynomial [0,1,4,4]

theorem run_prepared (M : EffNTM n) (old next width head start : Nat) (qs : List (Fin n))
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hs : Sequential start qs) (hg : 9≤gap)
    (hc : required M old next width head qs+n+1≤capacity)
    (hn : preparedSize M old next width head after word gap capacity≤limit) :
    ∃ k, k ≤ preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width head start after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width head n after (word++bits M old next width head qs)
            (gap+growth M old next width head qs) (capacity-consumed M old next width head qs) right) := by
  have hsize : commonSize M old next width head after≤limit := by simp only [preparedSize] at hn; omega
  have hstates := states_le M old next width head after
  have hseq := sequential_length qs start hs
  have hb := (data_bounds M old next width head qs after limit hsize (by omega)).1
  obtain ⟨k,hk,actual,ht,heq⟩ := run_polynomial M old next width head start qs after word gap capacity
    (limit+limit*(4*(limit*limit)+4*limit)) right hs hg hc (by
      simp only [preparedSize] at hn
      simp only [measure]
      omega)
  refine ⟨k,?_,actual,ht,heq⟩
  have hp : Polynomial.eval [0,1,4,4] limit=limit+limit*(4*(limit*limit)+4*limit) := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_assoc,Nat.mul_comm]
    omega
  simpa only [preparedPolynomial,Polynomial.eval_compose,hp] using hk

/-- The complete running-state source, in frozen row order, with the final
strict boundary check included. State n is retained for synthetic halts. -/
theorem run_all (M : EffNTM n) (old next width head : Nat)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width head (List.finRange n)+n+1≤capacity)
    (hn : preparedSize M old next width head after word gap capacity≤limit) :
    ∃ k, k ≤ preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width head 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width head n after (word++bits M old next width head (List.finRange n))
            (gap+growth M old next width head (List.finRange n))
            (capacity-((bits M old next width head (List.finRange n)).length+n)) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run_prepared M old next width head 0 (List.finRange n) after word gap capacity limit right
    (sequential_finRange n) hg hc hn
  exact ⟨k,hk,actual,ht,by simpa only [consumed,List.length_finRange] using heq⟩

end PNP.Intuitionistic.SATArithmetic.TransitionStateLoop
