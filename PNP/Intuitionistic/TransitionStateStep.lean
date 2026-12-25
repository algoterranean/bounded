import PNP.Intuitionistic.TransitionStateGuard
import PNP.Intuitionistic.TransitionSymbolSource
import PNP.Intuitionistic.TransitionStateAdvance

/-! One guarded running-state iteration: strict bound check, all four
symbol lists, then state advancement. Rejection at the state boundary is
clean, making this fixed body suitable for a runtime state loop. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionStateStep

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open TransitionSymbolSource (registers)

def process : TM 42771 := seq TransitionSymbolSource.machine TransitionStateAdvance.machine
def machine : TM 42931 := seq TransitionStateGuard.machine process
def required (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) :=
  max (n+1) (TransitionSymbolSource.required M old next width q head+1)
def nextTape (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  TransitionIndexSetup.inputTape (TransitionStateAdvance.setState (registers old next width q head))
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right

theorem next_input (M : EffNTM n) (old next width : Nat) (q q' : Fin n) (head : Nat)
    (after word : BitString) (gap capacity : Nat) (right : List Symbol) (hq : q.val+1=q'.val) :
    nextTape M old next width q head after word gap capacity right =
      TransitionSymbolSource.inputTape M old next width q' head 0 after word gap capacity right := by
  simp only [nextTape,TransitionSymbolSource.inputTape,TransitionIndexSetup.inputTape,TransitionIndexSetup.source,
    registers,TransitionListSource.template,ofTransition,TransitionStateAdvance.setState,TransitionSymbolRegister.setSymbol,
    TransitionDecodedCycle.context,Encoding.encodeMachineState,Encoding.encodeSymbol,hq]

theorem invalid (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : r.states+1≤capacity) (hi : r.states≤r.oldState) :
    ∃ k, k ≤ TransitionStateGuard.runtime r master word gap ∧
      steps machine ⟨.running machine.start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .reject,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ := by
  obtain ⟨a,ha,ht⟩ := TransitionStateGuard.run r master word gap capacity action right hc
  simp only [if_neg (show ¬r.oldState<r.states by omega)] at ht
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject TransitionStateGuard.machine process _ _ a ht
  exact ⟨k,by omega,hr⟩

def polynomial : Polynomial := Polynomial.add (Polynomial.compose TransitionStateGuard.polynomial [0,2])
  (Polynomial.add TransitionSymbolSource.preparedPolynomial (Polynomial.compose TransitionStateAdvance.polynomial [0,5,4]))

theorem run (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9≤gap) (hc : required M old next width q head ≤ capacity)
    (hn : TransitionSymbolSource.preparedSize M old next width q head after word gap capacity ≤ limit) :
    ∃ k, k ≤ polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        TransitionSymbolSource.inputTape M old next width q head 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (nextTape M old next width q head after (word++TransitionSymbolSource.bits M old next width q head)
            (gap+TransitionSymbolSource.growth M old next width q head)
            (capacity-(TransitionSymbolSource.bits M old next width q head).length-1) right) := by
  have hcguard : n+1≤capacity := Nat.le_trans (Nat.le_max_left _ _) hc
  have hcsource : TransitionSymbolSource.required M old next width q head+1≤capacity := Nat.le_trans (Nat.le_max_right _ _) hc
  let r := registers old next width q head
  have hvalid : r.oldState<r.states := q.isLt
  obtain ⟨a,ha,h0⟩ := TransitionStateGuard.run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap capacity 0 right hcguard
  simp only [if_pos hvalid] at h0
  obtain ⟨b,hb,middle,h1,heq⟩ := TransitionSymbolSource.run_prepared M old next width q head after word gap capacity limit right hg (by omega) hn
  have hbits := TransitionSymbolSource.emitted_le M old next width q head 4
  change (TransitionSymbolSource.bits M old next width q head).length ≤ TransitionSymbolSource.reserved M old next width q head 4 at hbits
  have hcap : 1≤capacity-(TransitionSymbolSource.bits M old next width q head).length := by
    simp only [TransitionSymbolSource.required] at hcsource; omega
  obtain ⟨c,hcc,h2⟩ := TransitionStateAdvance.run r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++TransitionSymbolSource.bits M old next width q head) (gap+TransitionSymbolSource.growth M old next width q head)
    (capacity-(TransitionSymbolSource.bits M old next width q head).length) 0 right hcap
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionStateAdvance.machine heq h2
  obtain ⟨d,hd,h12⟩ := seq_bounded_runs TransitionSymbolSource.machine TransitionStateAdvance.machine _ _ _ b c .accept h1 hactual
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionStateGuard.machine process _ _ _ a d .accept h0 h12
  refine ⟨k,?_,actual,hr,hphysical⟩
  have hbase := TransitionSymbolSource.registerSize_le M old next width q head after
  have hctx : (TransitionSymbolRegister.firstSix (registers old next width q head)).sum=(TransitionDecodedCycle.context r).sum := by
    simp only [TransitionSymbolRegister.firstSix,TransitionDecodedCycle.context,r,registers,
      TransitionListSource.template,ofTransition,Encoding.encodeSymbol,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [hctx] at hbase
  have hguard := TransitionStateGuard.runtime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) word gap (2*limit) (by
    simp only [TransitionSymbolSource.preparedSize,TransitionSymbolSource.sourceSize] at hn
    omega)
  have hsource : TransitionSymbolSource.sourceSize M old next width q head after≤limit := by
    simp only [TransitionSymbolSource.preparedSize] at hn; omega
  have hgrowth := (TransitionSymbolSource.source_bounds M old next width q head after limit hsource).1
  have hadvance := TransitionStateAdvance.runtime_le r (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after)
    (word++TransitionSymbolSource.bits M old next width q head) (gap+TransitionSymbolSource.growth M old next width q head)
    (4*(limit*limit)+5*limit) (by
      simp only [List.length_append] at hbase ⊢
      simp only [TransitionSymbolSource.preparedSize,TransitionSymbolSource.sourceSize] at hn
      omega)
  have hdouble : Polynomial.eval [0,2] limit=2*limit := by simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_comm]
  have hquad : Polynomial.eval [0,5,4] limit=4*(limit*limit)+5*limit := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [← Nat.mul_assoc,Nat.mul_comm (limit*limit) 4,Nat.mul_comm limit 5,Nat.add_comm]
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval_compose,hdouble,hquad]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionStateStep
