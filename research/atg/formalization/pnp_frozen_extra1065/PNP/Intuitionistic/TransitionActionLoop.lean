import PNP.Intuitionistic.TransitionActionStep
import PNP.TM.RepeatUntilReject

/-! Enumerate every remaining action in one frozen table list. The same
10,570-state machine handles every list length. Its accepting exit includes
the final strict list-boundary test and all temporary-index cleanup. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionActionLoop

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open PreservingRowLookup (Row)

def machine : TM 10570 := RepeatUntilReject.machine TransitionActionStep.machine
def codes (actions : List Registers) := actions.map TransitionDecodedCycle.code
def bits : List Registers → BitString
  | [] => []
  | r::rs => TransitionRegisterCycle.bits r++bits rs
def growth : List Registers → Nat
  | [] => 0
  | r::rs => r.nextState+growth rs
def weight : List Registers → Nat
  | [] => 0
  | r::rs => (fields r).sum+weight rs
def required : List Registers → Nat
  | [] => 0
  | r::rs => TransitionDecodedCycle.space r+2+required rs
def consumed (actions : List Registers) := (bits actions).length+actions.length

def Compatible (r : Registers) (actions : List Registers) :=
  ∀ a ∈ actions, TransitionDecodedCycle.context a=TransitionDecodedCycle.context r ∧ a.writeSymbol<4

theorem input_context (r t : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (action : Nat) (after word : BitString) (gap capacity : Nat) (right : List Symbol)
    (hc : TransitionDecodedCycle.context r=TransitionDecodedCycle.context t) :
    TransitionActionStep.inputTape r states start leading row trailing action after word gap capacity right =
      TransitionActionStep.inputTape t states start leading row trailing action after word gap capacity right := by
  simp only [TransitionActionStep.inputTape,TransitionIndexSetup.inputTape,TransitionIndexSetup.source,hc]

theorem nextState_le (r : Registers) : r.nextState ≤ (fields r).sum := by
  rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]
  simp only [List.sum_cons,List.sum_nil]; omega

theorem growth_le (actions : List Registers) : growth actions ≤ weight actions := by
  induction actions with
  | nil => exact Nat.le_refl _
  | cons r rs ih => have h := nextState_le r; simp only [growth,weight]; omega

theorem consumed_le (actions : List Registers) : consumed actions ≤ required actions := by
  induction actions with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have h := TransitionActionStep.bits_le_space r
    simp only [consumed,bits,List.length_append,List.length_cons,required] at *
    omega

theorem required_le (actions : List Registers) : required actions ≤ 2805*actions.length+249*weight actions := by
  induction actions with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨_,hspace⟩ := TransitionRegisterCycle.bounds r 0 ((fields r).sum+10) (by omega)
    have hm : r.nextState+r.writeSymbol+r.direction.val ≤ (fields r).sum := by
      rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]
      simp only [List.sum_cons,List.sum_nil]; omega
    simp only [TransitionRegisterCycle.spacePolynomial,Polynomial.eval,Nat.mul_zero,Nat.add_zero] at hspace
    simp only [required,weight,List.length_cons,TransitionDecodedCycle.space,Nat.mul_add,Nat.mul_one]
    omega

def stepPolynomial : Polynomial := Polynomial.add TransitionActionStep.polynomial TransitionActionStep.invalidPolynomial
def polynomial : Polynomial := Polynomial.mul [1,1] stepPolynomial

theorem run (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first : List Nat) (actions : List Registers) (after word : BitString) (gap capacity n : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s)
    (he : TransitionTableSelection.chosen row s=first++codes actions)
    (hgood : Compatible r actions) (hg : 9 ≤ gap) (hc : required actions ≤ capacity)
    (hn : (fields r).sum+weight actions+actions.length+
      (TransitionTableCycle.master states start leading row trailing s after).length+
      gap+word.length+capacity+first.length+20 ≤ n) :
    ∃ k, k ≤ (actions.length+1)*stepPolynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        TransitionActionStep.inputTape r states start leading row trailing first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionActionStep.inputTape r states start leading row trailing (first.length+actions.length)
            after (word++bits actions) (gap+growth actions) (capacity-consumed actions) right) := by
  induction actions generalizing first word gap capacity with
  | nil =>
    have hi : (TransitionTableSelection.chosen row s).length ≤ first.length := by
      simp only [codes,List.map_nil,List.append_nil] at he; rw [he]
      exact Nat.le_refl _
    obtain ⟨a,ha,actual,ht,heq⟩ := TransitionActionStep.invalid r states start leading row trailing s first.length after word gap capacity right hq hs hi
    have hctx : (TransitionDecodedCycle.context r).sum ≤ (fields r).sum := by
      rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]; omega
    have hb := TransitionActionStep.invalid_bound r states start leading row trailing s first.length after word gap capacity n (by
      simp only [weight,List.length_nil,Nat.add_zero] at hn; omega)
    obtain ⟨k,hk,hr⟩ := RepeatUntilReject.stop TransitionActionStep.machine _ _ a ht
    refine ⟨k,?_,actual,hr,?_⟩
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul,stepPolynomial,Polynomial.eval_add]; omega
    · simpa only [List.length_nil,bits,growth,consumed,List.append_nil,Nat.add_zero,Nat.sub_zero] using heq
  | cons a actions ih =>
    obtain ⟨hctx,hw⟩ := hgood a (List.mem_cons_self ..)
    have htail : Compatible r actions := fun v hv => hgood v (List.mem_cons_of_mem a hv)
    have hq' : a.oldState=leading.length := by
      have hh := congrArg (fun xs : List Nat => xs[5]!) hctx
      have hh' : a.oldState=r.oldState := hh
      exact hh'.trans hq
    have hs' : a.readSymbol=PreservingRowLookup.symbolIndex s := by
      have hh := congrArg (fun xs : List Nat => xs[6]!) hctx
      have hh' : a.readSymbol=r.readSymbol := hh
      exact hh'.trans hs
    have he' : TransitionTableSelection.chosen row s=TransitionSelectedCycle.values a first (codes actions) := by
      simpa only [codes,List.map_cons,TransitionSelectedCycle.values] using he
    have hreserve := TransitionMetadata.space_le (TransitionMetadata.residue (TransitionDecodedCycle.code a))
    have hcap : TransitionDecodedCycle.space a+2 ≤ capacity := by simp only [required] at hc; omega
    obtain ⟨i,hi,middle,ht,hphysical⟩ := TransitionActionStep.valid a states start leading row trailing s first (codes actions)
      after word gap capacity right hq' hs' he' hw (by simp only [TransitionActionStep.reserve]; omega) hcap
    rw [input_context a r states start leading row trailing first.length after word gap capacity right hctx] at ht
    rw [input_context a r states start leading row trailing (first.length+1) after (word++TransitionRegisterCycle.bits a)
      (gap+a.nextState) (capacity-(TransitionRegisterCycle.bits a).length-1) right hctx] at hphysical
    obtain ⟨hb,_⟩ := TransitionActionStep.bounds a states start leading row trailing s first (codes actions) after word gap capacity n he' hcap (by
      simp only [weight,List.length_cons] at hn; omega)
    have hbits := TransitionActionStep.bits_le_space a
    have hnext := nextState_le a
    have hfirst : (first++[TransitionDecodedCycle.code a]).length=first.length+1 := by simp only [List.length_append,List.length_cons,List.length_nil]
    have hhe : TransitionTableSelection.chosen row s=(first++[TransitionDecodedCycle.code a])++codes actions := by
      simpa only [codes,List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using he
    obtain ⟨j,hj,output,hu,heq⟩ := ih (first++[TransitionDecodedCycle.code a]) (word++TransitionRegisterCycle.bits a)
      (gap+a.nextState) (capacity-(TransitionRegisterCycle.bits a).length-1) hhe htail (by omega)
      (by simp only [required] at hc; omega) (by
        simp only [weight,List.length_cons] at hn
        simp only [hfirst,List.length_append]; omega)
    rw [hfirst] at hu heq
    obtain ⟨b,hbb,hb'⟩ := RepeatUntilReject.next TransitionActionStep.machine _ _ i ht
    change steps machine ⟨.running machine.start,
      TransitionActionStep.inputTape r states start leading row trailing first.length after word gap capacity right⟩ b =
      ⟨.running machine.start,middle⟩ at hb'
    obtain ⟨actual,hactual,hactualEq⟩ := run_of_tapeEquiv machine hphysical hu
    have hr : steps machine ⟨.running machine.start,
        TransitionActionStep.inputTape r states start leading row trailing first.length after word gap capacity right⟩ (b+j) =
        ⟨.halted .accept,actual⟩ := by rw [steps_add,hb']; exact hactual
    refine ⟨b+j,?_,actual,hr,?_⟩
    · have hp : TransitionActionStep.polynomial.eval n ≤ stepPolynomial.eval n := by
        simp only [stepPolynomial,Polynomial.eval_add]; omega
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at *
      omega
    · have hh := hactualEq.trans heq
      have hlen : (bits (a::actions)).length=(TransitionRegisterCycle.bits a).length+(bits actions).length := List.length_append
      have hcapEq : capacity-(TransitionRegisterCycle.bits a).length-1-consumed actions=capacity-consumed (a::actions) := by
        simp only [consumed,hlen,List.length_cons]; omega
      rw [hcapEq] at hh
      simpa only [bits,growth,List.length_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem run_polynomial (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first : List Nat) (actions : List Registers) (after word : BitString) (gap capacity n : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s)
    (he : TransitionTableSelection.chosen row s=first++codes actions)
    (hgood : Compatible r actions) (hg : 9 ≤ gap) (hc : required actions ≤ capacity)
    (hn : (fields r).sum+weight actions+actions.length+
      (TransitionTableCycle.master states start leading row trailing s after).length+
      gap+word.length+capacity+first.length+20 ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        TransitionActionStep.inputTape r states start leading row trailing first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionActionStep.inputTape r states start leading row trailing (first.length+actions.length)
            after (word++bits actions) (gap+growth actions) (capacity-consumed actions) right) := by
  obtain ⟨k,hk,actual,ht,heq⟩ := run r states start leading row trailing s first actions after word gap capacity n right hq hs he hgood hg hc hn
  have hb := Nat.mul_le_mul_right (stepPolynomial.eval n) (show actions.length+1 ≤ 1+n by omega)
  refine ⟨k,Nat.le_trans hk ?_,actual,ht,heq⟩
  simpa only [polynomial,Polynomial.eval_mul,Polynomial.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using hb

theorem fields_le_code (r a : Registers) (hc : TransitionDecodedCycle.context a=TransitionDecodedCycle.context r) :
    (fields a).sum ≤ (TransitionDecodedCycle.context r).sum+TransitionDecodedCycle.code a := by
  rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat,hc]
  simp only [List.sum_cons,List.sum_nil,TransitionDecodedCycle.code]
  omega

theorem weight_le_codes (r : Registers) (actions : List Registers) (hc : Compatible r actions) :
    weight actions ≤ actions.length*(TransitionDecodedCycle.context r).sum+(codes actions).sum := by
  induction actions with
  | nil => simp only [weight,codes,List.length_nil,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | cons a actions ih =>
    have h := fields_le_code r a (hc a (List.mem_cons_self ..)).1
    have ht := ih (fun v hv => hc v (List.mem_cons_of_mem a hv))
    simp only [codes] at ht
    simp only [weight,List.length_cons,codes,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem items_length (values : List Nat) : (StrictChoiceLookup.items values).length=values.sum+values.length := by
  induction values with
  | nil => rfl
  | cons v vs ih =>
    rw [StrictChoiceLookup.items_cons,List.length_append,PrefixCode.encodeNat_length,ih]
    simp only [List.sum_cons,List.length_cons]; omega

theorem list_budget (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol)
    (first : List Nat) (actions : List Registers)
    (he : TransitionTableSelection.chosen row s=first++codes actions) :
    actions.length+(codes actions).sum ≤ (TransitionTableSelection.master states start leading row trailing s).length := by
  rw [TransitionTableSelection.master_split]
  simp only [List.length_append,StrictChoiceLookup.list_length,items_length,he,List.length_append,List.sum_append_nat,codes,List.length_map]
  omega

theorem weight_bound (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol)
    (first : List Nat) (actions : List Registers) (n : Nat)
    (he : TransitionTableSelection.chosen row s=first++codes actions) (hc : Compatible r actions)
    (hn : (TransitionDecodedCycle.context r).sum+(TransitionTableSelection.master states start leading row trailing s).length ≤ n) :
    weight actions ≤ n*n+n ∧ actions.length ≤ n := by
  have hlist := list_budget states start leading row trailing s first actions he
  have hw := weight_le_codes r actions hc
  have hp := Nat.mul_le_mul (show actions.length ≤ n by omega) (show (TransitionDecodedCycle.context r).sum ≤ n by omega)
  exact ⟨by omega,by omega⟩

theorem required_bound (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row) (s : Symbol)
    (first : List Nat) (actions : List Registers) (n : Nat)
    (he : TransitionTableSelection.chosen row s=first++codes actions) (hc : Compatible r actions)
    (hn : (TransitionDecodedCycle.context r).sum+(TransitionTableSelection.master states start leading row trailing s).length ≤ n) :
    required actions ≤ 249*n*n+3054*n := by
  obtain ⟨hw,hl⟩ := weight_bound r states start leading row trailing s first actions n he hc hn
  have h := required_le actions
  rw [Nat.mul_assoc]
  omega

def preparedPolynomial : Polynomial := Polynomial.compose polynomial [0,3,1]

/-- A uniform bound from the table bytes and actual prepared tape size.
No decoded-action weight occurs in the caller's size assumption. -/
theorem run_prepared (r : Registers) (states start : Nat) (leading : List Row) (row : Row) (trailing : List Row)
    (s : Symbol) (first : List Nat) (actions : List Registers) (after word : BitString) (gap capacity n : Nat) (right : List Symbol)
    (hq : r.oldState=leading.length) (hs : r.readSymbol=PreservingRowLookup.symbolIndex s)
    (he : TransitionTableSelection.chosen row s=first++codes actions)
    (hgood : Compatible r actions) (hg : 9 ≤ gap) (hc : required actions ≤ capacity)
    (hn : (fields r).sum+(TransitionTableCycle.master states start leading row trailing s after).length+
      gap+word.length+capacity+first.length+20 ≤ n) :
    ∃ k, k ≤ preparedPolynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        TransitionActionStep.inputTape r states start leading row trailing first.length after word gap capacity right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual
          (TransitionActionStep.inputTape r states start leading row trailing (first.length+actions.length)
            after (word++bits actions) (gap+growth actions) (capacity-consumed actions) right) := by
  have hctx : (TransitionDecodedCycle.context r).sum ≤ (fields r).sum := by
    rw [← TransitionDecodedCycle.context_fields,List.sum_append_nat]; omega
  obtain ⟨hw,hl⟩ := weight_bound r states start leading row trailing s first actions n he hgood (by
    simp only [TransitionTableCycle.master,List.length_append] at hn; omega)
  obtain ⟨k,hk,actual,ht,heq⟩ := run_polynomial r states start leading row trailing s first actions after word gap capacity
    (n*n+3*n) right hq hs he hgood hg hc (by omega)
  refine ⟨k,?_,actual,ht,heq⟩
  have hpoly : (Polynomial.eval [0,3,1] n)=n*n+3*n := by
    simp only [Polynomial.eval,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
  simpa only [preparedPolynomial,Polynomial.eval_compose,hpoly] using hk

end PNP.Intuitionistic.SATArithmetic.TransitionActionLoop
