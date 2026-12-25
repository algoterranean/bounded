import PNP.Intuitionistic.TransitionListSource
import PNP.Intuitionistic.TransitionActionReset

/-! A reusable complete transition-list operation. The action counter is
reset after enumeration, reclaiming its storage. Only emitted bits consume
output capacity; the master-side gap retains decoded-state growth. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionListCycle

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open TransitionListSource

def machine : TM 10607 := seq TransitionListSource.machine TransitionActionReset.machine
def bits (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :=
  CNFEncoding.clauses (alternatives M old next width q head s)

theorem consumed_le (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol) :
    consumed M old next width q head s ≤ required M old next width q head s := by
  have h := TransitionActionLoop.consumed_le (actions M old next width q head s)
  have hs := source old next width (.running q) head s (M.choices q s)
  change TransitionActionLoop.bits (actions M old next width q head s)=_ at hs
  simp only [TransitionActionLoop.consumed,hs] at h
  simpa only [consumed,required,actions,prepare,List.length_map] using h

theorem context_bound (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity limit : Nat)
    (hn : preparedSize M old next width q head s after word gap capacity ≤ limit) :
    (TransitionDecodedCycle.context (template old next width (.running q) head s)).sum+
      (TransitionTableSelection.master n M.start.val (leading M q) (row M q) (trailing M q) s).length ≤ limit := by
  have hctx : (TransitionDecodedCycle.context (template old next width (.running q) head s)).sum ≤
      (fields (template old next width (.running q) head s)).sum := by
    rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]; omega
  rw [preparedSize,← master_length,TransitionTableCycle.master,List.length_append] at hn
  omega

theorem growth_bound (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity limit : Nat)
    (hn : preparedSize M old next width q head s after word gap capacity ≤ limit) :
    growth M old next width q head s ≤ limit*limit+limit := by
  have he : TransitionTableSelection.chosen (row M q) s=[]++TransitionActionLoop.codes (actions M old next width q head s) := by
    simp only [List.nil_append,actions,codes_prepare,chosen]
  have hw := (TransitionActionLoop.weight_bound (template old next width (.running q) head s)
    n M.start.val (leading M q) (row M q) (trailing M q) s [] (actions M old next width q head s) limit he
    (compatible old next width (.running q) head s (M.choices q s))
    (context_bound M old next width q head s after word gap capacity limit hn)).1
  exact Nat.le_trans (TransitionActionLoop.growth_le _) hw

theorem required_bound (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity limit : Nat)
    (hn : preparedSize M old next width q head s after word gap capacity ≤ limit) :
    required M old next width q head s ≤ 249*limit*limit+3054*limit := by
  apply TransitionActionLoop.required_bound (template old next width (.running q) head s)
    n M.start.val (leading M q) (row M q) (trailing M q) s []
  · simp only [List.nil_append,actions,codes_prepare,chosen]
  · exact compatible old next width (.running q) head s (M.choices q s)
  · exact context_bound M old next width q head s after word gap capacity limit hn

def polynomial : Polynomial := Polynomial.add TransitionListSource.polynomial [37,4,2]

theorem run (M : EffNTM n) (old next width : Nat) (q : Fin n) (head : Nat) (s : Symbol)
    (after word : BitString) (gap capacity limit : Nat) (right : List Symbol)
    (hg : 9 ≤ gap) (hc : required M old next width q head s ≤ capacity)
    (hn : preparedSize M old next width q head s after word gap capacity ≤ limit) :
    ∃ k, k ≤ polynomial.eval limit ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape M old next width q head s 0 after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (inputTape M old next width q head s 0 after (word++bits M old next width q head s)
            (gap+growth M old next width q head s) (capacity-(bits M old next width q head s).length) right) := by
  have hspace := consumed_le M old next width q head s
  have hcap : capacity-consumed M old next width q head s+(M.choices q s).length =
      capacity-(bits M old next width q head s).length := by
    simp only [consumed,bits] at *; omega
  obtain ⟨a,ha,middle,ht,heq⟩ := TransitionListSource.run_prepared M old next width q head s after word gap capacity limit right hg hc hn
  obtain ⟨b,hb,hu⟩ := TransitionActionReset.run (template old next width (.running q) head s)
    (UniversalBoundedNP.encodeMachine ⟨n,M⟩++after) (word++bits M old next width q head s)
    (gap+growth M old next width q head s) (capacity-consumed M old next width q head s) (M.choices q s).length right
  rw [hcap] at hu
  obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv TransitionActionReset.machine heq hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs TransitionListSource.machine TransitionActionReset.machine _ _ _ a b .accept ht hactual
  refine ⟨k,?_,actual,hr,hphysical⟩
  have hctx : (TransitionDecodedCycle.context (template old next width (.running q) head s)).sum ≤
      (fields (template old next width (.running q) head s)).sum := by
    rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]; omega
  have hgrowth := growth_bound M old next width q head s after word gap capacity limit hn
  simp only [preparedSize,masterSize] at hn
  simp only [TransitionActionReset.runtime,List.length_append] at hb
  have hreset : Polynomial.eval [37,4,2] limit=37+4*limit+2*(limit*limit) := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm limit 4, Nat.mul_comm (limit*limit) 2]
    omega
  rw [polynomial,Polynomial.eval_add,hreset]
  simp only [consumed,bits] at hspace hc hcap hb
  omega

end PNP.Intuitionistic.SATArithmetic.TransitionListCycle
