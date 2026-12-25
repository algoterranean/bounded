import PNP.Intuitionistic.TableauStepSource
import PNP.Intuitionistic.TableauRowAdvance

/-! Generate one complete adjacent-row source and advance both retained
bases to the next pair, restoring every traversal counter for reuse. -/
namespace PNP.Intuitionistic.SATArithmetic.TableauStepCycle

open PNP.Strings PNP.TM PNP.Complexity PNP.Problems
open TableauStepSource (registers)

def bits (M : EffNTM n) := TableauStepSource.bits M
def growth (M : EffNTM n) := TableauStepSource.growth M
def required (M : EffNTM n) (old next width : Nat) :=
  TableauStepSource.required M old next width+TableauRowAdvance.required (registers old next n width)
def consumed (M : EffNTM n) (old next width : Nat) :=
  (bits M old next width).length+2*TableauHistory.rowWidth n width

def machine : TM 115009 := seq TableauStepSource.machine TableauRowAdvance.machine
def polynomial : Polynomial := Polynomial.add TableauStepSource.polynomial TableauRowAdvance.polynomial
def preparedPolynomial : Polynomial := Polynomial.compose polynomial TransitionHeadLoop.expansion
def workspacePolynomial : Polynomial := Polynomial.add TableauStepSource.workspacePolynomial TableauRowAdvance.workspacePolynomial

theorem source (M : EffNTM n) (old next width : Nat) (rest : LocalConstraints.System) :
    bits M old next width++SystemWriter.source rest=SystemWriter.source (TableauStep.constraints M old next width++rest) :=
  TableauStepSource.source M old next width rest

theorem consumed_le_required (M : EffNTM n) (old next width : Nat) :
    consumed M old next width+1≤required M old next width := by
  have hs := TableauStepSource.bits_le_required M old next width
  have hr := TableauRowAdvance.consumed_le_required (registers old next n width)
  change 2*TableauHistory.rowWidth n width+1≤TableauRowAdvance.required (registers old next n width) at hr
  simp only [consumed,required,bits]; omega

theorem advanced_registers (old next states width : Nat) :
    TableauRowAdvance.result (registers old next states width)=
      registers (old+TableauHistory.rowWidth states width) (next+TableauHistory.rowWidth states width) states width := rfl

theorem run (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width≤capacity)
    (hn : TransitionHeadLoop.measure M old next width (List.range width) after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M (old+TableauHistory.rowWidth n width) (next+TableauHistory.rowWidth n width)
            width 0 0 after (word++bits M old next width) (gap+growth M old next width)
            (capacity-consumed M old next width) right) := by
  have hbits := TableauStepSource.bits_le_required M old next width
  have hc1 : TableauStepSource.required M old next width≤capacity := by simp only [required] at hc; omega
  have hc2 : TableauRowAdvance.required (registers old next n width)≤capacity-(bits M old next width).length := by
    simp only [required,bits] at *; omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TableauStepSource.run M old next width after word gap capacity limit right hg hc1 hn
  have hsize := TableauStepSource.context_size M old next width after
  have hbound : TableauStrideLoop.size (registers old next n width) (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
      (word++bits M old next width) (gap+growth M old next width)≤limit := by
    simp only [TransitionHeadLoop.measure] at hn
    change (TransitionDecodedCycle.context (registers old next n width)).sum+_+7≤_ at hsize
    simp only [List.length_append] at hsize
    simp only [TableauStrideLoop.size,List.length_append,growth,TableauStepSource.growth,bits]
    omega
  obtain ⟨b,hb,output,hu,hout⟩ := TableauRowAdvance.run (registers old next n width)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++bits M old next width)
    (gap+growth M old next width) (capacity-(bits M old next width).length) 0 limit right rfl rfl rfl hc2 hbound
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TableauRowAdvance.machine heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TableauStepSource.machine TableauRowAdvance.machine _ _ _ a b .accept ht hactual
  refine ⟨k,by rw [polynomial,Polynomial.eval_add]; omega,actual,hr,?_⟩
  have he := hphysical.trans hout
  rw [advanced_registers] at he
  change Tape.TapeEquiv actual (TransitionStateLoop.inputTape M (old+TableauHistory.rowWidth n width)
    (next+TableauHistory.rowWidth n width) width 0 0 after (word++bits M old next width)
    (gap+growth M old next width) (capacity-(bits M old next width).length-2*TableauHistory.rowWidth n width) right) at he
  have hcap : capacity-(bits M old next width).length-2*TableauHistory.rowWidth n width=capacity-consumed M old next width := by
    simp only [consumed]; omega
  rw [hcap] at he
  exact he

theorem run_prepared (M : EffNTM n) (old next width : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width≤capacity)
    (hn : TransitionHeadLoop.preparedSize M old next width after word gap capacity≤limit) :
    ∃ k, k≤preparedPolynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width 0 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M (old+TableauHistory.rowWidth n width) (next+TableauHistory.rowWidth n width)
            width 0 0 after (word++bits M old next width) (gap+growth M old next width)
            (capacity-consumed M old next width) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run M old next width after word gap capacity (TransitionHeadLoop.expansion.eval limit) right hg hc
    (TransitionHeadLoop.measure_le M old next width 0 (List.range width) after word gap capacity limit
      (TransitionHeadLoop.sequential_range width) hn)
  exact ⟨k,by simpa only [preparedPolynomial,Polynomial.eval_compose] using hk,actual,ht,heq⟩

theorem required_bound (M : EffNTM n) (old next width : Nat) (after : BitString) (limit : Nat)
    (hn : TransitionHeadLoop.commonSize M old next width after≤limit) :
    required M old next width≤workspacePolynomial.eval limit := by
  have hs := TableauStepSource.required_bound M old next width after limit hn
  have hcontext := TableauStepSource.context_size M old next width after
  have hr := TableauRowAdvance.required_bound (registers old next n width)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) [] 0 limit (by
      change (FrameContextSource.context (registers old next n width)).sum+_+0+0≤limit; omega)
  rw [workspacePolynomial,Polynomial.eval_add,required]; omega

end PNP.Intuitionistic.SATArithmetic.TableauStepCycle
