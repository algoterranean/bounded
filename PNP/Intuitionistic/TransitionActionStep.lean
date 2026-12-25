import PNP.Intuitionistic.TransitionActionAdvance
import PNP.Intuitionistic.TransitionActionCleanup

/-! One physical action-enumeration step. Success emits the selected term
and advances the persistent action value. End-of-list rejection restores the
entry layout unchanged. The master-side gap is an actual capacity, independent
of the selected transition's metadata decomposition. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionActionStep

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open PreservingRowLookup (Row)

def inputTape (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol) :=
  TransitionIndexSetup.inputTape r (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action right

def machine : TM 10570 := seq TransitionActionCleanup.machine TransitionActionAdvance.machine
def reserve (r : Registers) := TransitionMetadata.space (TransitionMetadata.residue (TransitionDecodedCycle.code r))+1

theorem input_eq (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol) (hg : reserve r ≤ gap) :
    TransitionLoadedCycle.inputTape r states start leading row trailing action after word (gap-reserve r) capacity right =
      inputTape r states start leading row trailing action after word gap capacity right := by
  have he : TransitionLoadedCycle.physicalGap r (gap-reserve r)=gap := by
    unfold TransitionLoadedCycle.physicalGap reserve at *; omega
  simp only [TransitionLoadedCycle.inputTape,inputTape,he]

theorem bits_le_space (r : Registers) : (TransitionRegisterCycle.bits r).length ≤ TransitionDecodedCycle.space r := by
  have h := TransitionRegisterCycle.bits_le_space r
  simp only [TransitionDecodedCycle.space,TransitionRegisterCycle.space]
  omega

def runtime (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) :=
  TransitionLoadedCycle.runtime r states start leading row trailing s first last after word (gap-reserve r) capacity+
    TransitionActionAdvance.runtime r (TransitionLoadedCycle.rawMaster states start leading row trailing after)
      (word++TransitionRegisterCycle.bits r) (gap+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length)

theorem valid (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s)
    (he : TransitionTableSelection.chosen row s=TransitionSelectedCycle.values r first last)
    (hw : r.writeSymbol<4) (hg : reserve r ≤ gap) (hc : TransitionDecodedCycle.space r+2 ≤ capacity) :
    ∃ k, k ≤ runtime r states start leading row trailing s first last after word gap capacity ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape r states start leading row trailing first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape r states start leading row trailing (first.length+1) after (word++TransitionRegisterCycle.bits r)
            (gap+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length-1) right) := by
  obtain ⟨a,ha,middle,ht,hphysical⟩ := TransitionLoadedCycle.run_capacity r states start leading row trailing s first last
    after word (gap-reserve r) capacity right hq hs he hw (by omega)
  rw [input_eq r states start leading row trailing first.length after word gap capacity right hg] at ht
  have hout : TransitionLoadedCycle.inputTape r states start leading row trailing first.length after (word++TransitionRegisterCycle.bits r)
      (gap-reserve r+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length) right =
      inputTape r states start leading row trailing first.length after (word++TransitionRegisterCycle.bits r)
        (gap+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length) right := by
    have hsub : gap-reserve r+r.nextState=gap+r.nextState-reserve r := by omega
    rw [hsub]
    exact input_eq _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  rw [hout] at hphysical
  obtain ⟨b,hb,hu⟩ := RejectCleanup.accept TransitionLoadedCycle.machine TransitionActionCleanup.cleanup _ _ a ht
  have hbits := bits_le_space r
  obtain ⟨c,hcc,hv⟩ := TransitionActionAdvance.run_capacity r
    (TransitionLoadedCycle.rawMaster states start leading row trailing after) (word++TransitionRegisterCycle.bits r)
    (gap+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length) first.length right (by omega)
  obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv TransitionActionAdvance.machine hphysical hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionActionCleanup.machine TransitionActionAdvance.machine _ _ _ b c .accept hu hactual
  exact ⟨k,by simp only [runtime]; omega,actual,hr,hactualEq⟩

theorem invalid (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s)
    (hi : (TransitionTableSelection.chosen row s).length ≤ action) :
    ∃ k, k ≤ TransitionActionCleanup.invalidRuntime r states start leading row trailing s action after word gap capacity ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape r states start leading row trailing action after word gap capacity right⟩ k =
        ⟨.halted .reject,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape r states start leading row trailing action after word gap capacity right) := by
  obtain ⟨a,ha,actual,ht,heq⟩ := TransitionActionCleanup.invalid r states start leading row trailing s action after word gap capacity right hq hs hi
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject TransitionActionCleanup.machine TransitionActionAdvance.machine _ _ a ht
  exact ⟨k,by omega,actual,hr,heq⟩

def polynomial : Polynomial := Polynomial.add TransitionLoadedCycle.polynomial TransitionActionAdvance.polynomial
def invalidPolynomial : Polynomial := Polynomial.add TransitionIndexSetup.polynomial
  (Polynomial.add TransitionTableSelection.polynomial [8,4])

theorem bounds (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first last : List Nat) (after word : BitString) (gap capacity n : Nat)
    (he : TransitionTableSelection.chosen row s=TransitionSelectedCycle.values r first last)
    (hc : TransitionDecodedCycle.space r+2 ≤ capacity)
    (hn : (fields r).sum+(TransitionTableCycle.master states start leading row trailing s after).length+
      gap+word.length+capacity+first.length+20 ≤ n) :
    runtime r states start leading row trailing s first last after word gap capacity ≤ polynomial.eval n ∧
      TransitionDecodedCycle.space r ≤ TransitionDecodedCycle.spacePolynomial.eval n := by
  obtain ⟨ha,hspace⟩ := TransitionLoadedCycle.bounds r states start leading row trailing s first last after word (gap-reserve r) capacity n he (by omega)
  have hctx : (TransitionDecodedCycle.context r).sum+r.nextState ≤ (fields r).sum := by
    rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]
    simp only [List.sum_cons,List.sum_nil]; omega
  have hm : (TransitionLoadedCycle.rawMaster states start leading row trailing after).length ≤
      (TransitionTableCycle.master states start leading row trailing s after).length := by
    simp only [TransitionLoadedCycle.rawMaster,TransitionTableCycle.master,TransitionTableSelection.master,List.length_append]; omega
  have hbits := bits_le_space r
  have hb := TransitionActionAdvance.runtime_le r (TransitionLoadedCycle.rawMaster states start leading row trailing after)
    (word++TransitionRegisterCycle.bits r) (gap+r.nextState) (capacity-(TransitionRegisterCycle.bits r).length) n (by
      simp only [List.length_append]; omega)
  exact ⟨by simp only [runtime,polynomial,Polynomial.eval_add]; omega,hspace⟩

theorem invalid_bound (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (action : Nat) (after word : BitString) (gap capacity n : Nat)
    (hn : (TransitionDecodedCycle.context r).sum+(TransitionTableCycle.master states start leading row trailing s after).length+
      gap+word.length+capacity+action+11 ≤ n) :
    TransitionActionCleanup.invalidRuntime r states start leading row trailing s action after word gap capacity ≤ invalidPolynomial.eval n := by
  have hm : (TransitionLoadedCycle.rawMaster states start leading row trailing after).length ≤
      (TransitionTableCycle.master states start leading row trailing s after).length := by
    simp only [TransitionLoadedCycle.rawMaster,TransitionTableCycle.master,TransitionTableSelection.master,List.length_append]; omega
  have hmaster : (TransitionTableSelection.master states start leading row trailing s).length ≤ n := by
    simp only [TransitionTableCycle.master,List.length_append] at hn; omega
  have ha := TransitionIndexSetup.runtime_le r (TransitionLoadedCycle.rawMaster states start leading row trailing after) word gap capacity action n (by omega)
  have hb := Polynomial.eval_mono TransitionTableSelection.polynomial hmaster
  have hc : TransitionActionCleanup.cleanupRuntime states start leading row trailing s action ≤ (Polynomial.eval [8,4] n) := by
    change 2*(TransitionTableSelection.master states start leading row trailing s).length+2*action+8 ≤ 8+n*(4+n*0)
    omega
  simp only [TransitionActionCleanup.invalidRuntime,invalidPolynomial,Polynomial.eval_add]
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionActionStep
