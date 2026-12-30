import BinaryPVIteration
import BinaryPVCompare
namespace D2682
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVGrammarBits ATG.BinaryPVIteration
noncomputable section
set_option maxHeartbeats 1500000

-- State is the low bit; the rest is the accumulated low-to-high
-- output. Actual prior clock prefix u gives next bit index |u|.
def aBit : Term 4:=bitT (.var 2) (len (.var 1))
def bBit : Term 4:=bitT (.var 3) (len (.var 1))
def orBit : Term 4:=chooseT aBit one bBit
def prevBit : Term 4:=bitT (.var 0) z
def flipBit : Term 4:=chooseT prevBit z one
def nextBitT : Term 4:=chooseT orBit flipBit prevBit
def two {n}:Term n:=succ one
def revStep : Code 4:=.compose
  (add (mul two (ms (.var 0) one))
    (add (mul (mul two (sh (.var 1) one)) nextBitT) nextBitT))
def revSeed : Code 2:=.compose z
def revCap : Code 3:=.compose (mul two (sh (.var 0) one))
def reverseLoop : Code 3:=.notation revSeed revStep revStep revCap
def reverseOrCode : Code 3:=.compose (ms (.app reverseLoop ![.var 0,.var 1,.var 2]) one)

def nextBit (a b s j:Nat):Nat :=
  if a/2^j%2=0 ∧ b/2^j%2=0 then s%2 else if s%2=0 then 1 else 0

theorem nextBit_bound (a b s j:Nat):nextBit a b s j≤1:=by
  unfold nextBit
  split <;> (try split) <;> omega

theorem orBit_exact (a b s u:Nat) :
    evalTerm orBit (push s (push u ![a,b])) =
      if a/2^u.size%2=0 then b/2^u.size%2 else 1 := by
  unfold orBit chooseT
  rw [evalTerm,eval_vec3,choose_exact]
  have ha:evalTerm aBit (push s (push u ![a,b]))=a/2^u.size%2:=bitCode_exact a u.size
  have hb:evalTerm bBit (push s (push u ![a,b]))=b/2^u.size%2:=bitCode_exact b u.size
  rw [ha,hb]
  rfl

theorem prevBit_exact (a b s u:Nat) :
    evalTerm prevBit (push s (push u ![a,b]))=s%2:=by
  unfold prevBit bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change s/2^0%2=s%2
  simp

theorem nextBit_exact (a b s u:Nat) :
    evalTerm nextBitT (push s (push u ![a,b]))=nextBit a b s u.size := by
  let e:=push s (push u ![a,b])
  change evalTerm (chooseT orBit flipBit prevBit) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact,orBit_exact,prevBit_exact]
  have hf:evalTerm flipBit e=(if s%2=0 then 1 else 0):=by
    unfold flipBit chooseT
    rw [evalTerm,eval_vec3,choose_exact,prevBit_exact]
    rfl
  rw [hf]
  unfold nextBit
  by_cases ha:a/2^u.size%2=0 <;> by_cases hb:b/2^u.size%2=0 <;> simp [ha,hb]

theorem revStep_exact (a b s u:Nat):
    evalCode revStep (push s (push u ![a,b]))=
      2*(s/2)+2^(u.size+1)*nextBit a b s u.size+nextBit a b s u.size := by
  change 2*(s/2)+(2*2^(u.size*Nat.size 1)*evalTerm nextBitT (push s (push u ![a,b]))+
    evalTerm nextBitT (push s (push u ![a,b])))=_
  rw [nextBit_exact,Nat.size_one,Nat.mul_one,pow_succ,Nat.mul_comm (2^u.size) 2]
  omega

def revAcc (a b:Nat):Nat→Nat
  | 0=>0
  | j+1=>2*(revAcc a b j/2)+2^(j+1)*nextBit a b (revAcc a b j) j+nextBit a b (revAcc a b j) j

theorem revAcc_bound (a b j:Nat):revAcc a b j<2^(j+1):=by
  induction j with
  | zero=>simp [revAcc]
  | succ j ih=>
    have hb:=nextBit_bound a b (revAcc a b j) j
    rw [revAcc,show 2^(j+1+1)=2^(j+1)*2 by rw [pow_succ]]
    have hdiv:=Nat.mod_add_div (revAcc a b j) 2
    have hmod:=Nat.mod_lt (revAcc a b j) (by decide:0<2)
    rcases Nat.eq_zero_or_pos (nextBit a b (revAcc a b j) j) with he|hp
    · rw [he,Nat.mul_zero,Nat.add_zero,Nat.add_zero];omega
    · have he:nextBit a b (revAcc a b j) j=1:=by omega
      rw [he,Nat.mul_one]
      omega

theorem revLoop_exact (g a b:Nat):
    evalCode reverseLoop (push g ![a,b])=revAcc a b g.size:=by
  induction g using Nat.strong_induction_on with
  | h g ih=>
    change recValue (evalCode revSeed) (evalCode revStep) (evalCode revStep) (evalCode revCap) ![a,b] g=_
    rw [recValue]
    split
    · rename_i hg
      subst g
      rw [Nat.size_zero]
      change capValue 0 _=0
      exact capValue_eq (Nat.zero_le _)
    · rename_i hg
      have hh:=ih (g/2) (by omega)
      change recValue (evalCode revSeed) (evalCode revStep) (evalCode revStep) (evalCode revCap) ![a,b] (g/2)=_ at hh
      dsimp only
      rw [hh,ite_self,revStep_exact]
      have hs:g.size=(g/2).size+1:=by simpa [msp] using size_half g hg
      rw [hs]
      change capValue (2*(revAcc a b (g/2).size/2)+2^((g/2).size+1)*nextBit a b (revAcc a b (g/2).size) (g/2).size+
        nextBit a b (revAcc a b (g/2).size) (g/2).size) (2*2^(g.size*Nat.size 1))=_
      rw [←revAcc,Nat.size_one,Nat.mul_one,hs]
      apply capValue_eq
      have hb:=revAcc_bound a b ((g/2).size+1)
      rw [pow_succ,Nat.mul_comm _ 2] at hb
      exact hb.le

theorem reverseOr_exact (g a b:Nat):
    evalCode reverseOrCode ![g,a,b]=revAcc a b g.size/2:=by
  change evalCode reverseLoop (fun j=>evalTerm ((![.var 0,.var 1,.var 2]:Fin 3→Term 3) j) ![g,a,b])/2^1=_
  rw [eval_vec3]
  change evalCode reverseLoop ![g,a,b]/2^1=_
  have he:(![g,a,b]:Args 3)=push g ![a,b]:=by
    funext j
    cases j using Fin.cases
    ·rfl
    ·rfl
  rw [he,revLoop_exact,pow_one]

theorem revAcc_low (a b j:Nat):
    revAcc a b (j+1)%2=nextBit a b (revAcc a b j) j:=by
  have hb:=nextBit_bound a b (revAcc a b j) j
  have he:2^(j+1)*nextBit a b (revAcc a b j) j=
      2*(2^j*nextBit a b (revAcc a b j) j):=by
    rw [pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]
  rw [revAcc,he]
  omega

theorem revAcc_payload_step (a b j:Nat):
    revAcc a b (j+1)/2=revAcc a b j/2+2^j*nextBit a b (revAcc a b j) j:=by
  have hb:=nextBit_bound a b (revAcc a b j) j
  have he:2^(j+1)*nextBit a b (revAcc a b j) j=
      2*(2^j*nextBit a b (revAcc a b j) j):=by
    rw [pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]
  rw [revAcc,he]
  omega

-- Actual physical clock built from native parameters (t,n,g,a,b).
def parentWidthNum :Term 5:=add (len (.var 1)) (len (.var 2))
def singleFieldClock :Term 5:=.app clockMul ![parentWidthNum,.var 2]
def fullClock :Term 5:=.app clockAdd ![singleFieldClock,singleFieldClock]
def source :Code 5:=.compose (.app reverseOrCode ![fullClock,.var 3,.var 4])

theorem fullClock_length (t n g a b:Nat):
    (evalTerm fullClock ![t,n,g,a,b]).size=2*(n.size+g.size).size*g.size:=by
  unfold fullClock
  rw [evalTerm,eval_vec2,clockAdd_exact]
  have he:(evalTerm singleFieldClock ![t,n,g,a,b]).size=(n.size+g.size).size*g.size:=by
    unfold singleFieldClock
    rw [evalTerm,eval_vec2,clockMul_exact]
    rfl
  rw [he,Nat.mul_assoc]
  omega

theorem source_exact (t n g a b:Nat):
    evalCode source ![t,n,g,a,b]=
      revAcc a b (2*(n.size+g.size).size*g.size)/2:=by
  change evalTerm (.app reverseOrCode ![fullClock,.var 3,.var 4]) ![t,n,g,a,b]=_
  rw [evalTerm,eval_vec3]
  change evalCode reverseOrCode ![evalTerm fullClock ![t,n,g,a,b],a,b]=_
  rw [reverseOr_exact,fullClock_length]

theorem source_paid (t n g a b:Nat)(h:2*(n.size+g.size).size*g.size≤t.size):
    evalCode source ![t,n,g,a,b]<2^t.size:=by
  rw [source_exact]
  have hb:=revAcc_bound a b (2*(n.size+g.size).size*g.size)
  rw [pow_succ] at hb
  apply (Nat.div_lt_iff_lt_mul (by decide:0<2)).2
  exact hb.trans_le (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) h))

theorem payload_mod (a b j k:Nat)(hk:k≤j):
    (revAcc a b (j+1)/2)%2^k=(revAcc a b j/2)%2^k:=by
  rw [revAcc_payload_step,show j=k+(j-k) by omega,pow_add,Nat.mul_assoc]
  rw [Nat.add_mul_mod_self_left]

theorem payload_newbit (a b j:Nat):
    (revAcc a b (j+1)/2).testBit j=decide (revAcc a b (j+1)%2=1):=by
  rw [Nat.testBit_eq_decide_div_mod_eq,revAcc_payload_step,revAcc_low]
  have hb:=revAcc_bound a b j
  rw [pow_succ] at hb
  have hsmall:revAcc a b j/2<2^j:=(Nat.div_lt_iff_lt_mul (by decide:0<2)).2 hb
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hsmall,Nat.zero_add]
  have hn:=nextBit_bound a b (revAcc a b j) j
  rw [Nat.mod_eq_of_lt (by omega:nextBit a b (revAcc a b j) j<2)]

theorem payload_address (a b n j:Nat)(hj:j<n):
    (revAcc a b n/2).testBit j=decide (revAcc a b (j+1)%2=1):=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases h:j=n
    · subst j;exact payload_newbit a b n
    · have hh:=payload_mod a b n (j+1) (by omega)
      have he:=congrArg (fun x:Nat=>x.testBit j) hh
      change (revAcc a b (n+1)/2%2^(j+1)).testBit j=(revAcc a b n/2%2^(j+1)).testBit j at he
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at he
      simp at he
      rw [he]
      exact ih (by omega)

theorem source_address (t n g a b j:Nat)
    (hj:j<2*(n.size+g.size).size*g.size):
    (evalCode source ![t,n,g,a,b]).testBit j=
      decide (revAcc a b (j+1)%2=1):=by
  rw [source_exact]
  exact payload_address _ _ _ _ hj

#print axioms payload_mod
#print axioms payload_newbit
#print axioms payload_address
#print axioms source_address
#print axioms revAcc_low
#print axioms revAcc_payload_step
#print axioms fullClock_length
#print axioms source_exact
#print axioms source_paid
#print axioms orBit_exact
#print axioms prevBit_exact
#print axioms nextBit_exact
#print axioms revStep_exact
#print axioms revAcc_bound
#print axioms revLoop_exact
#print axioms reverseOr_exact
end
end D2682
