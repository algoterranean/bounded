import WordFromQueries2446
namespace ATG.C2446
open ATG.C2430 ATG.C2438 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVProof
open PNP.TM PNP.Strings PNP.Complexity
set_option maxHeartbeats 1500000

/-- Same physical bounded simulation as A2438, but retaining every
    component of the final ordinary configuration, not only its verdict. -/
def finalField {n k:Nat}(tm:TM k)(p:Polynomial)(a:Term n)(i:Fin 4):Term n :=
  substTerm (![markedTime p a,markedCap p a,markedInit tm p a])
    (splitT (.var 1) (.app (runCode tm) (fun j=>.var j)) i)

theorem finalField_exact {n k:Nat}(tm:TM k)(p:Polynomial)(a:Term n)(x:Args n)(raw:BitString)
    (ha:evalTerm a x=markNum raw)(i:Fin 4):
    evalTerm (finalField tm p a i) x=
      enc (steps tm (initConfig tm raw) (Polynomial.eval p raw.length)) i := by
  let t:=evalTerm (markedTime p a) x
  let c:=evalTerm (markedCap p a) x
  have hlen:(evalTerm (wordClock a) x).size=raw.length:=wordClock_exact _ _ _ ha
  have ht:t.size=Polynomial.eval p raw.length:=by
    change (evalTerm (markedTime p a) x).size=_
    rw [markedTime,polyClock_exact,hlen]
  have hc:c.size=2*(raw.length+t.size):=by
    change (evalTerm (markedCap p a) x).size=_
    rw [markedCap,mulClock_exact,cClock_exact,addClock_exact,hlen]
  have hp:evalTerm (markedInit tm p a) x=pack c (enc (initConfig tm raw)):=by
    rw [markedInit,packT_exact]
    change pack c _=_
    congr 1
    funext i
    rw [eval_subst]
    change evalTerm (initTerms tm i) (fun _=>evalTerm a x)=_
    rw [ha]
    exact congrFun (initTerms_exact tm raw) i
  have hcap:2*(max (initConfig tm raw).tape.left.length (initConfig tm raw).tape.right.length+t.size)≤c.size:=by
    rw [hc]
    cases raw <;> simp [initConfig,initTape] <;> omega
  rw [finalField,eval_subst]
  have he:evalSub (![markedTime p a, markedCap p a, markedInit tm p a]) x=
      push t ![c,pack c (enc (initConfig tm raw))] := by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>have h:i=0:=Fin.eq_zero i;subst i; exact hp
  rw [he]
  have hsp:=congrFun (splitT_exact (.var 1) (.app (runCode tm) (fun j=>.var j))
    (push t ![c,pack c (enc (initConfig tm raw))])) i
  rw [hsp]
  change unpack c (evalCode (runCode tm) (push t ![c,pack c (enc (initConfig tm raw))])) i=_
  have hs:=stack_fits_capacity tm (initConfig tm raw) c t hcap
  rw [runCode_exact tm (initConfig tm raw) c t hs]
  have hf:=hs t.size (Nat.le_refl _)
  rw [unpack_pack c _ hf.1 hf.2 (sym_lt _),ht]

theorem stack_digit (s:List Symbol)(j:Nat):
  stack s / 4^j % 4 = sym (s.getD j .blank) := by
  induction s generalizing j with
  | nil=>simp [stack,sym,List.getD]
  | cons a s ih=>
    cases j with
    | zero=>
      rw [pow_zero,Nat.div_one]
      change stack (a::s) % 4=sym a
      rw [stack_top]
      rfl
    | succ j=>
      rw [pow_succ,Nat.mul_comm (4^j),←Nat.div_div_eq_div_mul,stack_pop]
      exact ih j

theorem stack_bit_digit (s:BitString)(j:Nat):
  stack (s.map bitToSymbol) / 4^j % 4 =
    if j<s.length then 1+(s.getD j false).toNat else 0 := by
  rw [stack_digit]
  by_cases h:j<s.length
  · have h':j<(s.map bitToSymbol).length:=by simpa using h
    rw [if_pos h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h',Option.getD_some,
      List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
    cases s[j] <;> rfl
  · have h':(s.map bitToSymbol).length≤j:=by simpa using Nat.not_lt.mp h
    rw [if_neg h,List.getD_eq_getElem?_getD,List.getElem?_eq_none h']
    rfl

/-- Read a base-four symbol at an arbitrary numeric position from an
    encoded tape stack; no unbounded arithmetic exponentiation is used. -/
def digitT {n:Nat}(stackNum index:Term n):Term n :=
  topT (ms stackNum (mul two index))
theorem digitT_exact {n:Nat}(stackNum index:Term n)(x:Args n):
    evalTerm (digitT stackNum index) x=evalTerm stackNum x / 4^(evalTerm index x)%4 := by
  rw [digitT,topT_exact]
  change evalTerm stackNum x / 2^(2*evalTerm index x)%4=_
  rw [pow_mul]
  rfl

def rightStackT {n k:Nat}(tm:TM k)(p:Polynomial):Term n :=
  finalField tm p (tupleMark n) 3
def directDigit {n k:Nat}(tm:TM k)(p:Polynomial):Term (n+1) :=
  digitT (weaken (rightStackT tm p)) (.var 0)
def directPresence {n k:Nat}(tm:TM k)(p:Polynomial):Code (n+1) :=
  .compose (chooseT (eqT (directDigit tm p) z) z one)
def directBit {n k:Nat}(tm:TM k)(p:Polynomial):Code (n+1) :=
  .compose (eqT (directDigit tm p) two)

/-- Ordinary output postcondition: at the paid clock, the symbols to the
    right of the head are exactly the output bits. Nothing is assumed
    about the formed model or its witness generation. -/
def RightOutput {n k:Nat}(tm:TM k)(p:Polynomial)(f:Args n→BitString):Prop :=
  ∀ x:Args n,
    let raw:=rawTuple x
    (steps tm (initConfig tm raw) (p.eval raw.length)).tape.right=(f x).map bitToSymbol

theorem rightStack_exact {n k:Nat}(tm:TM k)(p:Polynomial)(f:Args n→BitString)(h:RightOutput tm p f)
    (x:Args n):evalTerm (rightStackT tm p) x=stack ((f x).map bitToSymbol) := by
  rw [rightStackT,finalField_exact tm p (tupleMark n) x (rawTuple x) (tupleMark_exact x)]
  change stack (steps tm (initConfig tm (rawTuple x)) (p.eval (rawTuple x).length)).tape.right=_
  rw [h x]

theorem directDigit_exact {n k:Nat}(tm:TM k)(p:Polynomial)(f:Args n→BitString)(h:RightOutput tm p f)
    (x:Args n)(j:Nat):
    evalTerm (directDigit tm p) (push j x)=if j<(f x).length then 1+((f x).getD j false).toNat else 0 := by
  rw [directDigit,digitT_exact,eval_weaken,rightStack_exact tm p f h]
  exact stack_bit_digit (f x) j

theorem directPresence_exact {n k:Nat}(tm:TM k)(p:Polynomial)(f:Args n→BitString)(h:RightOutput tm p f)
    (x:Args n)(j:Nat):
    (evalCode (directPresence tm p) (push j x)=1 ↔ j<(f x).length) ∧
    evalCode (directPresence tm p) (push j x)≤1 := by
  change (_ = 1 ↔ _) ∧ _≤1
  change (evalTerm (chooseT (eqT (directDigit tm p) z) z one) (push j x)=1 ↔ _) ∧
    evalTerm (chooseT (eqT (directDigit tm p) z) z one) (push j x)≤1
  rw [chooseT_value,eqT_value,directDigit_exact tm p f h]
  by_cases hj:j<(f x).length
  · simp [hj,z,one,succ,evalTerm,evalCode]
  · simp [hj,z,one,succ,evalTerm,evalCode]

theorem directBit_exact {n k:Nat}(tm:TM k)(p:Polynomial)(f:Args n→BitString)(h:RightOutput tm p f)
    (x:Args n)(j:Nat):
    (evalCode (directBit tm p) (push j x)=1 ↔ (f x).getD j false=true) ∧
    evalCode (directBit tm p) (push j x)≤1 := by
  change (evalTerm (eqT (directDigit tm p) two) (push j x)=1 ↔ _) ∧
    evalTerm (eqT (directDigit tm p) two) (push j x)≤1
  rw [eqT_value,directDigit_exact tm p f h]
  change ((if (if j<(f x).length then 1+((f x).getD j false).toNat else 0)=2 then 1 else 0)=1 ↔ _) ∧
    (if (if j<(f x).length then 1+((f x).getD j false).toNat else 0)=2 then 1 else 0)≤1
  by_cases hj:j<(f x).length
  · cases he:(f x).getD j false <;> simp [hj,he, Bool.toNat]
  · have he:(f x).getD j false=false:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.not_lt.mp hj)]
      rfl
    simp [hj,he]

/-- Direct polynomial-clocked ordinary TM output→formed output function.
    It needs no separately synthesized ordinary P presence/bit queries. -/
theorem right_output_formed {n k:Nat}(tm:TM k)(p:Polynomial)(f:Args n→BitString)(h:RightOutput tm p f):
    ∃ c:Code n,∀ x:Args n,evalCode c x=markNum (f x) := by
  let clk:=markedCap p (tupleMark n)
  refine ⟨.compose (outTerm (directPresence tm p) (directBit tm p) clk),?_⟩
  intro x
  apply formed_word_exact _ _ _ x (f x)
  · have hi:evalTerm (tupleMark n) x=markNum (rawTuple x):=tupleMark_exact x
    have hlen:(evalTerm (wordClock (tupleMark n)) x).size=(rawTuple x).length:=wordClock_exact _ _ _ hi
    have hs:=steps_tape_lengths tm (initConfig tm (rawTuple x)) (p.eval (rawTuple x).length)
    rw [h x,List.length_map] at hs
    have hinit:(initConfig tm (rawTuple x)).tape.right.length≤(rawTuple x).length:=by
      generalize rawTuple x=a
      cases a <;> simp [initConfig,initTape]
    change (f x).length≤(evalTerm (markedCap p (tupleMark n)) x).size
    rw [markedCap,mulClock_exact,cClock_exact,addClock_exact,markedTime,polyClock_exact,hlen]
    omega
  · exact directPresence_exact tm p f h x
  · exact directBit_exact tm p f h x

#print axioms finalField_exact
#print axioms right_output_formed
end ATG.C2446
