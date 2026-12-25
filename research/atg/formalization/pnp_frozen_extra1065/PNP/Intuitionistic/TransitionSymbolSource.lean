import PNP.Intuitionistic.TransitionListCycle
import PNP.Intuitionistic.TransitionSymbolRegister
import PNP.TM.Repeat

/-! Enumerate all four read-symbol lists for one running state and head
position. Four is the fixed alphabet size, compiled into finite control.
Action and symbol counters both return to zero, and borrowed counter cells
are restored to output capacity. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionSymbolSource

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open TransitionSymbolRegister (setSymbol)

def symbol : Nat → Symbol
  | 0 => .zero
  | 1 => .one
  | 2 => .blank
  | _ => .mark

theorem symbol_index (i : Nat) (hi : i<4) : Encoding.encodeSymbol (symbol i)=i := by
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i+4 => omega

def registers (old next width : Nat) (q : Fin n) (head : Nat) :=
  TransitionListSource.template old next width (.running q) head .zero
def inputTape (M : EffNTM n) (old next width : Nat) (q : Fin n) (head index : Nat)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  TransitionIndexSetup.inputTape (setSymbol (registers old next width q head) index)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right

theorem input_eq (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) :
    inputTape M old next width q head (Encoding.encodeSymbol s) after word gap capacity right =
      TransitionListSource.inputTape M old next width q head s 0 after word gap capacity right := rfl

def prefixSum (f : Symbol → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => prefixSum f i+f (symbol i)

theorem prefixSum_mono (f : Symbol → Nat) (i j : Nat) (hij : i≤j) : prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i=j+1
    · subst i; exact Nat.le_refl _
    · have h := ih (by omega); simp only [prefixSum]; omega

def emitted (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) : Nat → BitString
  | 0 => []
  | i+1 => emitted M old next width q head i++TransitionListCycle.bits M old next width q head (symbol i)
def gained (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) :=
  prefixSum (TransitionListSource.growth M old next width q head)
def reserved (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) :=
  prefixSum (TransitionListSource.required M old next width q head)
def bits (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) := emitted M old next width q head 4
def growth (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) := gained M old next width q head 4
def required (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) := reserved M old next width q head 4+5

theorem bits_le_required (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :
    (TransitionListCycle.bits M old next width q head s).length ≤ TransitionListSource.required M old next width q head s := by
  have h := TransitionListCycle.consumed_le M old next width q head s
  simp only [TransitionListSource.consumed] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem emitted_le (M : EffNTM n) (old next width : Nat) (q : Fin n) (head i : Nat) :
    (emitted M old next width q head i).length ≤ reserved M old next width q head i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have h := bits_le_required M old next width q head (symbol i)
    simp only [emitted,List.length_append,reserved,prefixSum] at *
    omega

theorem source (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) :
    bits M old next width q head = CNFEncoding.clauses
      (TableauStep.symbols.flatMap (TransitionListSource.alternatives M old next width q head)) := by
  simp only [bits,emitted,symbol,TableauStep.symbols,List.flatMap_cons,List.flatMap_nil,
    CNFEncoding.clauses_append,TransitionListCycle.bits,List.nil_append,List.append_nil,List.append_assoc]

def baseSize (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (after : BitString) :=
  TransitionListSource.preparedSize M old next width q head .zero after [] 0 0

theorem preparedSize_eq (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity : Nat) :
    TransitionListSource.preparedSize M old next width q head s after word gap capacity =
      baseSize M old next width q head after+3*Encoding.encodeSymbol s+gap+word.length+capacity := by
  simp only [baseSize,TransitionListSource.preparedSize,TransitionListSource.masterSize,TransitionListSource.template,
    fields,TransitionPositionSource.before,ofTransition,Encoding.encodeMachineState,Encoding.encodeSymbol,
    List.sum_append_nat,List.sum_cons,List.sum_nil,List.length_nil,Encoding.encodeDir]
  omega

theorem registerSize_le (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (after : BitString) :
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+
      (TransitionSymbolRegister.firstSix (registers old next width q head)).sum ≤ baseSize M old next width q head after := by
  simp only [baseSize,TransitionListSource.preparedSize,TransitionListSource.masterSize,TransitionListSource.template,
    fields,TransitionPositionSource.before,ofTransition,Encoding.encodeMachineState,Encoding.encodeSymbol,
    List.sum_append_nat,List.sum_cons,List.sum_nil,List.length_nil,Encoding.encodeDir,
    registers,TransitionSymbolRegister.firstSix,List.length_append]
  omega

def stage : TM 10662 := seq TransitionListCycle.machine TransitionSymbolRegister.advance
def repeated : TM 42649 := Repeat.machine stage 4
def machine : TM 42713 := seq repeated TransitionSymbolRegister.reset
def stagePolynomial : Polynomial := Polynomial.add TransitionListCycle.polynomial TransitionSymbolRegister.advancePolynomial
def polynomial : Polynomial := Polynomial.add (Polynomial.scalarMul 4 stagePolynomial)
  (Polynomial.add TransitionSymbolRegister.resetPolynomial [1])

def measure (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) :=
  baseSize M old next width q head after+gap+word.length+capacity+growth M old next width q head+12

def atStage (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) (i : Nat) :=
  inputTape M old next width q head i after (word++emitted M old next width q head i)
    (gap+gained M old next width q head i) (capacity-((emitted M old next width q head i).length+i)) right

theorem stage_run (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol) (i : Nat)
    (hi : i<4) (hg : 9≤gap) (hc : required M old next width q head ≤ capacity)
    (hn : measure M old next width q head after word gap capacity ≤ limit) :
    ∃ k, k ≤ stagePolynomial.eval limit ∧ ∃ actual,
      steps stage ⟨.running stage.start,atStage M old next width q head after word gap capacity right i⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (atStage M old next width q head after word gap capacity right (i+1)) := by
  have hemit := emitted_le M old next width q head i
  have hemit' := emitted_le M old next width q head (i+1)
  have hreserve := prefixSum_mono (TransitionListSource.required M old next width q head) (i+1) 4 (by omega)
  have hgrow := prefixSum_mono (TransitionListSource.growth M old next width q head) i 4 (by omega)
  have hgrow' := prefixSum_mono (TransitionListSource.growth M old next width q head) (i+1) 4 (by omega)
  change reserved M old next width q head (i+1) ≤ reserved M old next width q head 4 at hreserve
  change gained M old next width q head i ≤ growth M old next width q head at hgrow
  change gained M old next width q head (i+1) ≤ growth M old next width q head at hgrow'
  have hrstep : reserved M old next width q head (i+1)=reserved M old next width q head i+
      TransitionListSource.required M old next width q head (symbol i) := rfl
  have hbits := bits_le_required M old next width q head (symbol i)
  have hcapacity : TransitionListSource.required M old next width q head (symbol i)+1 ≤
      capacity-((emitted M old next width q head i).length+i) := by
    simp only [required] at hc
    omega
  have hsize : TransitionListSource.preparedSize M old next width q head (symbol i) after
      (word++emitted M old next width q head i) (gap+gained M old next width q head i)
      (capacity-((emitted M old next width q head i).length+i)) ≤ limit := by
    rw [preparedSize_eq,symbol_index i hi,List.length_append]
    simp only [measure] at hn
    omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TransitionListCycle.run M old next width q head (symbol i) after
    (word++emitted M old next width q head i) (gap+gained M old next width q head i)
    (capacity-((emitted M old next width q head i).length+i)) limit right (by omega) (by omega) hsize
  rw [← input_eq,symbol_index i hi] at ht heq
  have hword : (word++emitted M old next width q head i)++TransitionListCycle.bits M old next width q head (symbol i) =
      word++emitted M old next width q head (i+1) := by rw [emitted,List.append_assoc]
  have hgap : gap+gained M old next width q head i+TransitionListSource.growth M old next width q head (symbol i) =
      gap+gained M old next width q head (i+1) := by simp only [gained,prefixSum,Nat.add_assoc]
  rw [hword,hgap] at heq
  let r := setSymbol (registers old next width q head) i
  obtain ⟨b,hb,hu⟩ := TransitionSymbolRegister.advance_run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++emitted M old next width q head (i+1)) (gap+gained M old next width q head (i+1))
    (capacity-((emitted M old next width q head i).length+i)-(TransitionListCycle.bits M old next width q head (symbol i)).length) 0 right (by omega)
  have hbound := registerSize_le M old next width q head after
  have hadvance := TransitionSymbolRegister.advanceRuntime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++emitted M old next width q head (i+1)) (gap+gained M old next width q head (i+1)) limit (by
      change (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+(gap+gained M old next width q head (i+1))+
        (TransitionSymbolRegister.firstSix (registers old next width q head)).sum+i+
        (word++emitted M old next width q head (i+1)).length ≤ limit
      simp only [List.length_append] at hbound ⊢
      simp only [measure] at hn
      simp only [required] at hc
      omega)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionSymbolRegister.advance heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionListCycle.machine TransitionSymbolRegister.advance _ _ _ a b .accept ht hactual
  refine ⟨k,by rw [stagePolynomial,Polynomial.eval_add]; omega,actual,hr,?_⟩
  have hcap : capacity-((emitted M old next width q head i).length+i)-
      (TransitionListCycle.bits M old next width q head (symbol i)).length-1 =
      capacity-((emitted M old next width q head (i+1)).length+(i+1)) := by
    rw [emitted,List.length_append]
    omega
  rw [hcap] at hphysical
  exact hphysical

theorem run (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width q head ≤ capacity)
    (hn : measure M old next width q head after word gap capacity ≤ limit) :
    ∃ k, k ≤ polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width q head 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width q head 0 after (word++bits M old next width q head)
            (gap+growth M old next width q head) (capacity-(bits M old next width q head).length) right) := by
  obtain ⟨a,ha,middle,ht,heq⟩ := Repeat.bounded_runs_equiv stage 4 0
    (atStage M old next width q head after word gap capacity right) (stagePolynomial.eval limit)
    (fun i _ hi => stage_run M old next width q head after word gap capacity limit right i hi hg hc hn)
  simp only [atStage,emitted,gained,prefixSum,List.append_nil,List.length_nil,Nat.add_zero,Nat.sub_zero] at ht
  change Tape.TapeEquiv middle (inputTape M old next width q head 4 after (word++bits M old next width q head)
    (gap+growth M old next width q head) (capacity-((bits M old next width q head).length+4)) right) at heq
  have hbits : (bits M old next width q head).length ≤ reserved M old next width q head 4 := emitted_le M old next width q head 4
  have hcap : 1≤capacity-((bits M old next width q head).length+4) := by
    simp only [required] at hc; omega
  let r := setSymbol (registers old next width q head) 4
  obtain ⟨b,hb,hu⟩ := TransitionSymbolRegister.reset_run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++bits M old next width q head) (gap+growth M old next width q head)
    (capacity-((bits M old next width q head).length+4)) 0 right hcap
  have hbound := registerSize_le M old next width q head after
  have hreset := TransitionSymbolRegister.resetRuntime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++bits M old next width q head) (gap+growth M old next width q head) limit (by
      change (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+(gap+growth M old next width q head)+
        (TransitionSymbolRegister.firstSix (registers old next width q head)).sum+4+(word++bits M old next width q head).length ≤ limit
      simp only [List.length_append] at hbound ⊢
      simp only [measure] at hn
      simp only [required] at hc
      omega)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionSymbolRegister.reset heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs repeated TransitionSymbolRegister.reset _ _ _ a b .accept ht hactual
  refine ⟨k,?_,actual,hr,?_⟩
  · rw [polynomial,Polynomial.eval_add,Polynomial.eval_scalarMul,Polynomial.eval_add]
    have hone : Polynomial.eval [1] limit=1 := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero]
    rw [hone]
    omega
  · have hfree : capacity-((bits M old next width q head).length+4)+4=capacity-(bits M old next width q head).length := by omega
    change Tape.TapeEquiv actual (inputTape M old next width q head 0 after (word++bits M old next width q head)
      (gap+growth M old next width q head) (capacity-((bits M old next width q head).length+4)+4) right) at hphysical
    rw [hfree] at hphysical
    exact hphysical

def sourceSize (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (after : BitString) :=
  baseSize M old next width q head after+12
def preparedSize (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) :=
  sourceSize M old next width q head after+gap+word.length+capacity

/-- Workspace can be allocated from source data alone: its bound does not
depend on the capacity being allocated, the output prefix, or the gap. -/
theorem source_bounds (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (after : BitString) (limit : Nat)
    (hn : sourceSize M old next width q head after ≤ limit) :
    growth M old next width q head ≤ 4*(limit*limit)+4*limit ∧
      required M old next width q head ≤ 996*(limit*limit)+12216*limit+5 := by
  have hsize (s : Symbol) : TransitionListSource.preparedSize M old next width q head s after [] 0 0 ≤ limit := by
    have hs := Encoding.encodeSymbol_lt s
    rw [preparedSize_eq]
    simp only [List.length_nil,sourceSize] at hn ⊢
    omega
  have h0 := TransitionListCycle.growth_bound M old next width q head .zero after [] 0 0 limit (hsize .zero)
  have h1 := TransitionListCycle.growth_bound M old next width q head .one after [] 0 0 limit (hsize .one)
  have h2 := TransitionListCycle.growth_bound M old next width q head .blank after [] 0 0 limit (hsize .blank)
  have h3 := TransitionListCycle.growth_bound M old next width q head .mark after [] 0 0 limit (hsize .mark)
  have r0 := TransitionListCycle.required_bound M old next width q head .zero after [] 0 0 limit (hsize .zero)
  have r1 := TransitionListCycle.required_bound M old next width q head .one after [] 0 0 limit (hsize .one)
  have r2 := TransitionListCycle.required_bound M old next width q head .blank after [] 0 0 limit (hsize .blank)
  have r3 := TransitionListCycle.required_bound M old next width q head .mark after [] 0 0 limit (hsize .mark)
  simp only [Nat.mul_assoc] at r0 r1 r2 r3
  simp only [growth,gained,required,reserved,prefixSum,symbol,Nat.zero_add]
  omega

def preparedPolynomial : Polynomial := Polynomial.compose polynomial [0,5,4]

/-- Uniform actual-machine runtime from prepared tape size. Four list
growths are bounded from the encoded table, rather than supplied as extra
decoded metadata in the size premise. -/
theorem run_prepared (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width q head ≤ capacity)
    (hn : preparedSize M old next width q head after word gap capacity ≤ limit) :
    ∃ k, k ≤ preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width q head 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width q head 0 after (word++bits M old next width q head)
            (gap+growth M old next width q head) (capacity-(bits M old next width q head).length) right) := by
  have hsource : sourceSize M old next width q head after ≤ limit := by
    simp only [preparedSize] at hn; omega
  have hb := (source_bounds M old next width q head after limit hsource).1
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width q head after word gap capacity
    (4*(limit*limit)+5*limit) right hg hc (by
      simp only [preparedSize,sourceSize] at hn
      simp only [measure]
      omega)
  refine ⟨k,?_,actual,ht,heq⟩
  have hpoly : Polynomial.eval [0,5,4] limit=4*(limit*limit)+5*limit := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [← Nat.mul_assoc,Nat.mul_comm (limit*limit) 4,Nat.mul_comm limit 5,Nat.add_comm]
  simpa only [preparedPolynomial,Polynomial.eval_compose,hpoly] using hk

end PNP.Intuitionistic.SATArithmetic.TransitionSymbolSource
