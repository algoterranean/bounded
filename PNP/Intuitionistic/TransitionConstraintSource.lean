import PNP.Intuitionistic.TransitionHeadLoop
import PNP.Intuitionistic.TransitionSourceTags
import PNP.Intuitionistic.SystemWriter

/-! A complete transition-choice constraint in the existing SystemWriter
source format: opening flag, all head/state/symbol/action alternatives, and
the closing tag. The retained context is restored for the frame constraints. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionConstraintSource

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems TransitionPositionSource

def bits (M : EffNTM n) (old next width : Nat) :=
  false::(TransitionHeadLoop.bits M old next width (List.range width)++[true,true])
def required (M : EffNTM n) (old next width : Nat) :=
  TransitionHeadLoop.required M old next width (List.range width)+width+4
def tail : TM 111161 := seq TransitionHeadLoop.complete (TransitionSourceTags.pair true true)
def machine : TM 111200 := seq (TransitionSourceTags.bit false) tail
def polynomial : Polynomial := Polynomial.add TransitionSourceTags.bitPolynomial
  (Polynomial.add TransitionHeadLoop.completePolynomial TransitionSourceTags.pairPolynomial)
def preparedPolynomial : Polynomial := Polynomial.compose polynomial TransitionHeadLoop.expansion
def workspacePolynomial : Polynomial := Polynomial.add TransitionHeadLoop.workspacePolynomial [3]

theorem source (M : EffNTM n) (old next width : Nat) (rest : LocalConstraints.System) :
    bits M old next width++SystemWriter.source rest=SystemWriter.source (TableauStep.choices M old next width::rest) := by
  rw [bits,TransitionHeadLoop.all_source]
  simp only [SystemWriter.source,List.cons_append,List.append_assoc]

theorem bits_le_required (M : EffNTM n) (old next width : Nat) :
    (bits M old next width).length+1≤required M old next width := by
  have h := TransitionHeadLoop.consumed_le M old next width (List.range width)
  simp only [TransitionHeadLoop.consumed,List.length_range] at h
  simp only [bits,required,List.length_cons,List.length_append,List.length_nil]
  omega

theorem run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width≤capacity)
    (hn : TransitionHeadLoop.measure M old next width (List.range width) after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width 0 0 after (word++bits M old next width)
            (gap+TransitionHeadLoop.growth M old next width (List.range width)) (capacity-(bits M old next width).length) right) := by
  let r := TransitionStateLoop.registers old next n width 0 0
  have hcons := TransitionHeadLoop.consumed_le M old next width (List.range width)
  simp only [TransitionHeadLoop.consumed,List.length_range] at hcons
  have hc1 : 1≤capacity := by simp only [required] at hc; omega
  have hc2 : TransitionHeadLoop.required M old next width (List.range width)+width+1≤capacity-1 := by
    simp only [required] at hc; omega
  have hc3 : 2≤capacity-1-(TransitionHeadLoop.bits M old next width (List.range width)).length := by
    simp only [required] at hc; omega
  obtain ⟨a,ha,ht⟩ := TransitionSourceTags.bit_run false r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    word gap capacity 0 right hc1
  obtain ⟨b,hb,middle,hu,heq⟩ := TransitionHeadLoop.complete_run M old next width after (word++[false]) gap (capacity-1) limit right hg hc2 (by
    simp only [TransitionHeadLoop.measure,List.length_append,List.length_cons,List.length_nil] at hn ⊢; omega)
  obtain ⟨c,hcc,hv⟩ := TransitionSourceTags.pair_run true true r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    ((word++[false])++TransitionHeadLoop.bits M old next width (List.range width))
    (gap+TransitionHeadLoop.growth M old next width (List.range width))
    (capacity-1-(TransitionHeadLoop.bits M old next width (List.range width)).length) 0 right hc3
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv (TransitionSourceTags.pair true true) heq hv
  obtain ⟨bc,hbc,huv⟩ := seq_bounded_runs TransitionHeadLoop.complete (TransitionSourceTags.pair true true) _ _ _ b c .accept hu hactual
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (TransitionSourceTags.bit false) tail _ _ _ a bc .accept ht huv
  refine ⟨k,?_,actual,hr,?_⟩
  · have hsize := TransitionHeadStep.context_size M old next width 0 after
    have hcommon := TransitionHeadLoop.head_size M old next width 0 after (Nat.zero_le width)
    have hbound1 := TransitionSourceTags.bitRuntime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap limit (by
      change _+gap+(TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width 0 0)).sum+word.length≤limit
      simp only [TransitionHeadLoop.measure] at hn; omega)
    have hbound2 := TransitionSourceTags.pairRuntime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
      ((word++[false])++TransitionHeadLoop.bits M old next width (List.range width))
      (gap+TransitionHeadLoop.growth M old next width (List.range width)) limit (by
        simp only [List.length_append,List.length_cons,List.length_nil] at hsize ⊢
        change _+_+(TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width 0 0)).sum+_≤limit
        simp only [TransitionHeadLoop.measure] at hn; omega)
    rw [polynomial,Polynomial.eval_add,Polynomial.eval_add]; omega
  · have hcap : capacity-1-(TransitionHeadLoop.bits M old next width (List.range width)).length-2=
        capacity-(bits M old next width).length := by
      simp only [bits,List.length_cons,List.length_append,List.length_nil]; omega
    change Tape.TapeEquiv actual (TransitionStateLoop.inputTape M old next width 0 0 after
      (((word++[false])++TransitionHeadLoop.bits M old next width (List.range width))++[true,true])
      (gap+TransitionHeadLoop.growth M old next width (List.range width))
      (capacity-1-(TransitionHeadLoop.bits M old next width (List.range width)).length-2) right) at hphysical
    rw [hcap] at hphysical
    simpa only [bits,List.append_assoc,List.cons_append,List.nil_append] using hphysical

theorem run_prepared (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width≤capacity)
    (hn : TransitionHeadLoop.preparedSize M old next width after word gap capacity≤limit) :
    ∃ k, k≤preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width 0 0 after (word++bits M old next width)
            (gap+TransitionHeadLoop.growth M old next width (List.range width)) (capacity-(bits M old next width).length) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width after word gap capacity (TransitionHeadLoop.expansion.eval limit) right hg hc
    (TransitionHeadLoop.measure_le M old next width 0 (List.range width) after word gap capacity limit
      (TransitionHeadLoop.sequential_range width) hn)
  exact ⟨k,by simpa only [preparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

theorem required_bound (M : EffNTM n) (old next width : Nat) (after : BitString) (limit : Nat)
    (hn : TransitionHeadLoop.commonSize M old next width after≤limit) :
    required M old next width≤workspacePolynomial.eval limit := by
  have hw := TransitionHeadLoop.width_le M old next width after
  have hb := TransitionHeadLoop.required_bound M old next width (List.range width) after limit hn
    (by rw [List.length_range]; omega) (fun head hh => Nat.le_of_lt (List.mem_range.mp hh))
  rw [workspacePolynomial,Polynomial.eval_add]
  simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero]
  simp only [required]; omega

end PNP.Intuitionistic.SATArithmetic.TransitionConstraintSource
