import PNP.Intuitionistic.TransitionConstraintSource
import PNP.Intuitionistic.FrameContextSource

/-! A fixed machine generating every constraint between adjacent tableau
rows from their retained context and actual encoded transition table. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauStepSource

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems

def registers (old next states width : Nat) := TransitionStateLoop.registers old next states width 0 0
def bits (M : EffNTM n) (old next width : Nat) :=
  TransitionConstraintSource.bits M old next width++FrameContextSource.bits (registers old next n width)
def required (M : EffNTM n) (old next width : Nat) :=
  TransitionConstraintSource.required M old next width+FrameContextSource.required (registers old next n width)
def growth (M : EffNTM n) (old next width : Nat) :=
  TransitionHeadLoop.growth M old next width (List.range width)
def machine : TM 113238 := seq TransitionConstraintSource.machine FrameContextSource.machine

def polynomial : Polynomial := Polynomial.add TransitionConstraintSource.polynomial FrameContextSource.polynomial
def preparedPolynomial : Polynomial := Polynomial.compose polynomial TransitionHeadLoop.expansion
def workspacePolynomial : Polynomial := Polynomial.add TransitionConstraintSource.workspacePolynomial FrameContextSource.workspacePolynomial

theorem source (M : EffNTM n) (old next width : Nat) (rest : LocalConstraints.System) :
    bits M old next width++SystemWriter.source rest=SystemWriter.source (TableauStep.constraints M old next width++rest) := by
  rw [bits,List.append_assoc,FrameContextSource.source,TransitionConstraintSource.source]
  rfl

theorem bits_le_required (M : EffNTM n) (old next width : Nat) :
    (bits M old next width).length+1≤required M old next width := by
  have ht := TransitionConstraintSource.bits_le_required M old next width
  have hf := FrameContextSource.bits_le_required (registers old next n width)
  simp only [bits,required,List.length_append]
  omega

theorem context_size (M : EffNTM n) (old next width : Nat) (after : BitString) :
    (FrameContextSource.context (registers old next n width)).sum+
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+7≤TransitionHeadLoop.commonSize M old next width after := by
  have h := TransitionHeadStep.context_size M old next width 0 after
  have hh := TransitionHeadLoop.head_size M old next width 0 after (Nat.zero_le width)
  change (FrameContextSource.context (registers old next n width)).sum+_+12≤_ at h
  omega

theorem run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width≤capacity)
    (hn : TransitionHeadLoop.measure M old next width (List.range width) after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width 0 0 after (word++bits M old next width)
            (gap+growth M old next width) (capacity-(bits M old next width).length) right) := by
  have htbits := TransitionConstraintSource.bits_le_required M old next width
  have hc1 : TransitionConstraintSource.required M old next width≤capacity := by simp only [required] at hc; omega
  have hc2 : FrameContextSource.required (registers old next n width)≤capacity-(TransitionConstraintSource.bits M old next width).length := by
    simp only [required] at hc; omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TransitionConstraintSource.run M old next width after word gap capacity limit right hg hc1 hn
  obtain ⟨b,hb,hu⟩ := FrameContextSource.run (registers old next n width)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++TransitionConstraintSource.bits M old next width)
    (gap+growth M old next width) (capacity-(TransitionConstraintSource.bits M old next width).length) 0 right hc2
  have hsize := context_size M old next width after
  have hbound := (FrameContextSource.bounds (registers old next n width)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (gap+growth M old next width)
    (word++TransitionConstraintSource.bits M old next width).length limit (by
      simp only [TransitionHeadLoop.measure] at hn
      simp only [List.length_append] at hsize
      simp only [List.length_append,growth]; omega)).1
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv FrameContextSource.machine heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionConstraintSource.machine FrameContextSource.machine _ _ _ a b .accept ht hactual
  refine ⟨k,by rw [polynomial,Polynomial.eval_add]; omega,actual,hr,?_⟩
  change Tape.TapeEquiv actual (TransitionStateLoop.inputTape M old next width 0 0 after
    ((word++TransitionConstraintSource.bits M old next width)++FrameContextSource.bits (registers old next n width))
    (gap+growth M old next width)
    (capacity-(TransitionConstraintSource.bits M old next width).length-(FrameContextSource.bits (registers old next n width)).length) right) at hphysical
  have hcap : capacity-(TransitionConstraintSource.bits M old next width).length-(FrameContextSource.bits (registers old next n width)).length=
      capacity-(bits M old next width).length := by simp only [bits,List.length_append]; omega
  rw [hcap] at hphysical
  simpa only [bits,List.append_assoc] using hphysical

theorem run_prepared (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width≤capacity)
    (hn : TransitionHeadLoop.preparedSize M old next width after word gap capacity≤limit) :
    ∃ k, k≤preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width 0 0 after (word++bits M old next width)
            (gap+growth M old next width) (capacity-(bits M old next width).length) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width after word gap capacity (TransitionHeadLoop.expansion.eval limit) right hg hc
    (TransitionHeadLoop.measure_le M old next width 0 (List.range width) after word gap capacity limit
      (TransitionHeadLoop.sequential_range width) hn)
  exact ⟨k,by simpa only [preparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

theorem required_bound (M : EffNTM n) (old next width : Nat) (after : BitString) (limit : Nat)
    (hn : TransitionHeadLoop.commonSize M old next width after≤limit) :
    required M old next width≤workspacePolynomial.eval limit := by
  have ht := TransitionConstraintSource.required_bound M old next width after limit hn
  have hs := context_size M old next width after
  have hf := (FrameContextSource.bounds (registers old next n width)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) 0 0 limit (by omega)).2
  rw [workspacePolynomial,Polynomial.eval_add,required]
  omega

end PNP.Intuitionistic.SATArithmetic.TableauStepSource
