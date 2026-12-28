import GeoSISPVVerify1097
import GeoSISSigned1097

/-! A literal closed binary-PV total-search sentence with a formed
polynomial-bit existential bound and formed pure geometry verifier.
The standard truth theorem is exact; no claim of an internal
iWPHP derivation or witnessing theorem formalization. -/
namespace ATG.GeoSISPVSentence1097
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVCompare ATG.BinaryPVCut ATG.BinaryPVFOL
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVVerify1097
open ATG.GeoSISLift1095 ATG.GeoSISPack1095 ATG.GeoSISVerifier1096 ATG.GeoSISMarkedTotal1096 ATG.GeoSISWord1095
noncomputable section
set_option maxHeartbeats 3000000

def doubleClock {k:Nat}(a:Term k):Term k:=.app clockAdd ![a,a]
def fourClock {k:Nat}(a:Term k):Term k:=doubleClock (doubleClock a)
def witnessClock {k:Nat}(a:Term k):Term k:=.app clockMul ![fourClock a,fourClock a]
def witnessBound {k:Nat}(a:Term k):Term k:=sh (witnessClock a) one

theorem doubleClock_exact {k:Nat}(a:Term k)(x:Args k):
    (evalTerm (doubleClock a) x).size=2*(evalTerm a x).size:=by
  change (evalCode clockAdd (fun j=>evalTerm (![a,a] j) x)).size=_
  rw [eval_vec2,clockAdd_exact]
  omega
theorem fourClock_exact {k:Nat}(a:Term k)(x:Args k):
    (evalTerm (fourClock a) x).size=4*(evalTerm a x).size:=by
  unfold fourClock
  rw [doubleClock_exact,doubleClock_exact]
  omega
theorem witnessClock_exact {k:Nat}(a:Term k)(x:Args k):
    (evalTerm (witnessClock a) x).size=16*(evalTerm a x).size*(evalTerm a x).size:=by
  change (evalCode clockMul (fun j=>evalTerm (![fourClock a,fourClock a] j) x)).size=_
  rw [eval_vec2,clockMul_exact,fourClock_exact]
  ring
theorem witnessBound_exact {k:Nat}(a:Term k)(x:Args k):
    evalTerm (witnessBound a) x=2^(16*(evalTerm a x).size*(evalTerm a x).size):=by
  change 2^((evalTerm (witnessClock a) x).size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one,witnessClock_exact]

theorem accepted_word_bounded (q n m a w:Nat)
    (h:evalCode pureVerifierCode ![q,n,m,a,w]=1):
    w<2^(16*a.size*a.size):=by
  have hp:verifyPure q n m a w=true:=(pureVerifier_exact _ _ _ _ _).1 h
  by_cases hh:markedInputOK q n m a=true
  · have hS:markedInputSem q n m a:=(markedInput_exact _ _ _ _).1 hh
    have hq:=hS.1
    have hn:=hS.2.1
    have hm:1≤m:=by have he:=hS.2.2.1; unfold mapInputWidth at he;omega
    have hell:1≤bitlen q:=by simp [bitlen]
    have hl:=hS.2.2.2.1
    rw [sizeNat_eq_size] at hl
    unfold inputPayloadLength at hl
    have hIn:n*m*bitlen q≤a.size:=by omega
    have hbits:=rank_payload_bound m n (bitlen q) hm hn hell
    have hpoly:dim m*dim m*bitlen q≤16*a.size*a.size:=by
      exact Nat.le_trans hbits
        (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hIn) hIn)
    have hw:sizeNat w≤dim m*dim m*bitlen q:=by
      by_contra! hn'
      simp [verifyPure,hh,not_le.mpr hn'] at hp
    exact Nat.lt_of_lt_of_le ((size_bound_exact _ _).1 hw)
      (Nat.pow_le_pow_right (by decide) hpoly)
  · have hf:markedInputOK q n m a=false:=by cases ht:markedInputOK q n m a <;> simp_all
    have hw:w=0:=by simpa [verifyPure,hf] using hp
    rw [hw]
    exact Nat.two_pow_pos _

/-- The exact closed formula in the binary-PV language.
    q,n,m,a universally quantified; w existentially quantified and
    bounded by the explicitly formed witnessBound term. -/
def pureStatement : Form 0 :=
  .all (.all (.all (.all (.some
    (.and (.le (.var 0) (witnessBound (.var 1)))
      (.eq (.app pureVerifierCode ![.var 4,.var 3,.var 2,.var 1,.var 0]) one))))))

theorem pureStatement_standard : Holds standardStructure Fin.elim0 pureStatement :=by
  intro q n m a
  obtain ⟨w,h⟩:=pureVerifier_total q n m a
  refine ⟨w,?_,?_⟩
  · change w≤value standardStructure (witnessBound (.var 1)) _
    rw [standard_value,witnessBound_exact]
    change w≤2^(16*a.size*a.size)
    exact Nat.le_of_lt (accepted_word_bounded _ _ _ _ _ h)
  · change value standardStructure (.app pureVerifierCode ![.var 4,.var 3,.var 2,.var 1,.var 0]) _=value standardStructure one _
    rw [standard_value,standard_value]
    change evalCode pureVerifierCode _=1
    have he:(fun i=>evalTerm (![.var 4,.var 3,.var 2,.var 1,.var 0] i)
      (extend w (extend a (extend m (extend n (extend q (Fin.elim0 : Env standardStructure 0)))))))=
      ![q,n,m,a,w]:=by funext i;fin_cases i <;> rfl
    rw [he]
    exact h

/-- Every accepted pure code on a valid marked prime input has an explicit
signed nonzero short SIS kernel. No claim of internal derivability. -/
theorem accepted_prime_signed_kernel (q n m a w:Nat)(hp:Nat.Prime q)
    (hLegal:markedInputSem q n m a)
    (h:evalCode pureVerifierCode ![q,n,m,a,w]=1):
    (∀ i,i<m→GeoSISSigned1097.signedVector q (readWord q m w) i=-1 ∨
      GeoSISSigned1097.signedVector q (readWord q m w) i=0 ∨ GeoSISSigned1097.signedVector q (readWord q m w) i=1) ∧
    (∃ i,i<m ∧ GeoSISSigned1097.signedVector q (readWord q m w) i≠0) ∧
    (∀ r,r<n→GeoSISSigned1097.sumI m (fun i=>(readCell q m a r i:Int)*GeoSISSigned1097.signedVector q (readWord q m w) i)%(q:Int)=0) ∧
    sumN m (fun i=>(GeoSISSigned1097.signedVector q (readWord q m w) i).natAbs^2)≤m :=by
  have hmark:markedInputOK q n m a=true:=(markedInput_exact _ _ _ _).2 hLegal
  have he:verifyPure q n m a w=true:=(pureVerifier_exact _ _ _ _ _).1 h
  unfold verifyPure at he
  rw [if_pos hmark] at he
  have hpure:GeoSISPrime1096.PurePoint q n m (readCell q m a) (readWord q m w):=by
    by_cases hb:sizeNat w≤dim m*dim m*bitlen q
    · rw [if_pos hb] at he
      exact (pure_core_exact _ _ _ _ _).1 he
    · simp [hb] at he
  exact GeoSISSigned1097.pure_word_short_integer_kernel hLegal.1 hp hpure

#print axioms witnessBound_exact
#print axioms pureStatement_standard
#print axioms accepted_prime_signed_kernel
end
end ATG.GeoSISPVSentence1097
