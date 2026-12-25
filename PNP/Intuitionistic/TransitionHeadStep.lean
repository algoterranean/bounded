import PNP.Intuitionistic.TransitionHeadGuard
import PNP.Intuitionistic.TransitionHeadSource
import PNP.Intuitionistic.TransitionHeadAdvance

/-! Strict head check, all running/halted alternatives, and physical head
advance. The boundary failure restores the complete input tape. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionHeadStep

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource

def process : TM 110835 := seq TransitionHeadSource.machine TransitionHeadAdvance.machine
def machine : TM 110995 := seq TransitionHeadGuard.machine process
def required (M : EffNTM n) (old next width head : Nat) :=
  max (width+1) (TransitionHeadSource.required M old next width head+1)
def polynomial : Polynomial := Polynomial.add (Polynomial.compose TransitionHeadGuard.polynomial [0,2])
  (Polynomial.add TransitionHeadSource.polynomial TransitionHeadAdvance.polynomial)

theorem bits_le (M : EffNTM n) (old next width head : Nat) :
    (TransitionHeadSource.bits M old next width head).length≤TransitionHeadSource.required M old next width head := by
  have hr := TransitionStateLoop.consumed_le M old next width head (List.finRange n)
  have hh := TransitionHeadSource.halt_bits_le old next n width head
  simp only [TransitionStateLoop.consumed,List.length_finRange] at hr
  simp only [TransitionHeadSource.bits,TransitionHeadSource.runningBits,List.length_append,TransitionHeadSource.required]
  omega

theorem invalid (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : r.width+1≤capacity) (hi : r.width≤r.head) :
    ∃ k, k≤TransitionHeadGuard.runtime r master word gap ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .reject,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionHeadGuard.run r master word gap capacity action right hc
  simp only [if_neg (show ¬r.head<r.width by omega)] at ht
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject TransitionHeadGuard.machine process _ _ a ht
  exact ⟨k,by omega,hr⟩

theorem context_size (M : EffNTM n) (old next width head : Nat) (after : BitString) :
    (TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width head 0)).sum+
      (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after).length+12≤
        TransitionStateLoop.commonSize M old next width head after := by
  simp only [TransitionDecodedCycle.context,TransitionStateLoop.registers,List.sum_cons,List.sum_nil,
    List.length_append,TransitionStateLoop.commonSize]; omega

theorem run (M : EffNTM n) (old next width head : Nat) (after word : BitString)
    (gap capacity limit : Nat) (right : List Symbol)
    (hhead : head<width) (hg : 9≤gap) (hc : required M old next width head≤capacity)
    (hn : TransitionHeadSource.measure M old next width head after word gap capacity≤limit) :
    ∃ k, k≤polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,TransitionStateLoop.inputTape M old next width head 0 after word gap capacity right⟩ k=
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionStateLoop.inputTape M old next width (head+1) 0 after (word++TransitionHeadSource.bits M old next width head)
            (gap+TransitionHeadSource.growth M old next width head)
            (capacity-(TransitionHeadSource.bits M old next width head).length-1) right) := by
  have hguardcap : width+1≤capacity := Nat.le_trans (Nat.le_max_left _ _) hc
  have hsourcecap : TransitionHeadSource.required M old next width head+1≤capacity := Nat.le_trans (Nat.le_max_right _ _) hc
  let r := TransitionStateLoop.registers old next n width head 0
  obtain ⟨a,ha,h0⟩ := TransitionHeadGuard.run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right hguardcap
  simp only [if_pos (show r.head<r.width from hhead)] at h0
  obtain ⟨b,hb,middle,h1,heq⟩ := TransitionHeadSource.run M old next width head after word gap capacity limit right hg (by omega) hn
  have hbits := bits_le M old next width head
  obtain ⟨c,hcc,h2⟩ := TransitionHeadAdvance.run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++TransitionHeadSource.bits M old next width head) (gap+TransitionHeadSource.growth M old next width head)
    (capacity-(TransitionHeadSource.bits M old next width head).length) 0 right (by omega)
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionHeadAdvance.machine heq h2
  obtain ⟨d,hd,h12⟩ := seq_bounded_runs TransitionHeadSource.machine TransitionHeadAdvance.machine _ _ _ b c .accept h1 hactual
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionHeadGuard.machine process _ _ _ a d .accept h0 h12
  refine ⟨k,?_,actual,hr,hphysical⟩
  have hsize := context_size M old next width head after
  have hmeasure : TransitionStateLoop.commonSize M old next width head after+
      TransitionHeadSource.growth M old next width head+gap+word.length+capacity≤limit := hn
  have hguard := TransitionHeadGuard.runtime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap (2*limit) (by
    change _+gap+2*(TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width head 0)).sum+word.length+7≤2*limit
    omega)
  have hadvance := TransitionHeadAdvance.runtime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++TransitionHeadSource.bits M old next width head) (gap+TransitionHeadSource.growth M old next width head) limit (by
      simp only [List.length_append]
      simp only [List.length_append] at hsize
      change _+_+(TransitionDecodedCycle.context (TransitionStateLoop.registers old next n width head 0)).sum+_≤limit
      omega)
  have hdouble : Polynomial.eval [0,2] limit=2*limit := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_comm]
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_compose,hdouble]; omega

end PNP.Intuitionistic.SATArithmetic.TransitionHeadStep
