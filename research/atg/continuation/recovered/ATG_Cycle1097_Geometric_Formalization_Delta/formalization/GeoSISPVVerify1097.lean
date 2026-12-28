import GeoSISPVChecks1097

/-! Complete pure marked geometric verifier as an intrinsic binary-PV
formed code. No prime test, arbitrary-function symbol, or unguarded
number-value recursion is introduced. -/
namespace ATG.GeoSISPVVerify1097
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVNamedPower ATG.BinaryPVOpenInduction ATG.BinaryPVSharpSearch1071
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVForall1097 ATG.GeoSISPVLocal1097
open ATG.GeoSISPVChecks1097
open ATG.GeoSISPVSums1097 (chooseTerm_exact)
open ATG.GeoSISLift1095 ATG.GeoSISPrime1096 ATG.GeoSISPack1095 ATG.GeoSISWord1095
open ATG.GeoSISVerifier1096 ATG.GeoSISMarkedTotal1096
noncomputable section
set_option maxHeartbeats 3000000

def headerT : Term 5:=.app headerCode ![.var 0,.var 1,.var 2,.var 3]
theorem headerT_exact (q n m a w:Nat):
    evalTerm headerT ![q,n,m,a,w]=1 ↔ inputHeaderOK q n m a=true :=by
  change evalCode headerCode (fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3] j) ![q,n,m,a,w])=1↔_
  have he:(fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3] j) ![q,n,m,a,w])=![q,n,m,a]:=by
    funext j;fin_cases j <;> rfl
  rw [he,headerCode_exact]

theorem headerT_bound (q n m a w:Nat):evalTerm headerT ![q,n,m,a,w]≤1:=by
  change evalCode headerCode (fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3] j) ![q,n,m,a,w])≤1
  have he:(fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3] j) ![q,n,m,a,w])=![q,n,m,a]:=by
    funext j;fin_cases j <;> rfl
  rw [he]
  exact test_bound headerFormula ![q,n,m,a]

/-- Header alone suffices to bound all input scans before reading cells. -/
theorem header_dimensions (q n m a:Nat)(hh:inputHeaderOK q n m a=true):
    q≠0 ∧ n≤a.size ∧ m≤a.size :=by
  have h:3≤q ∧ 1≤n ∧ mapInputWidth q n≤m ∧ sizeNat a=inputPayloadLength q n m+1:=by
    simpa [inputHeaderOK] using hh
  obtain ⟨hq,hn,hm,hl⟩:=h
  rw [sizeNat_eq_size] at hl
  have he:1≤bitlen q:=by simp [bitlen]
  have hm':1≤m:=by unfold mapInputWidth at hm;omega
  have hnm:n≤n*m:=by simpa using Nat.mul_le_mul_left n hm'
  have hmn:m≤n*m:=by simpa using Nat.mul_le_mul_right m hn
  have hp:n*m≤n*m*bitlen q:=by simpa using Nat.mul_le_mul_left (n*m) he
  unfold inputPayloadLength at hl
  exact ⟨by omega,by omega,by omega⟩

def markedT : Term 5:=chooseT headerT inputAll z

theorem markedT_bound (q n m a w:Nat):evalTerm markedT ![q,n,m,a,w]≤1:=by
  unfold markedT
  rw [chooseTerm_exact]
  split
  · change 0≤1;decide
  · exact allT_bound _ _ _ _

theorem markedT_exact (q n m a w:Nat):
    evalTerm markedT ![q,n,m,a,w]=1 ↔ markedInputOK q n m a=true :=by
  unfold markedT
  rw [chooseTerm_exact]
  by_cases h:inputHeaderOK q n m a=true
  · have he:evalTerm headerT ![q,n,m,a,w]=1:=(headerT_exact _ _ _ _ _).2 h
    simp only [he,one_ne_zero,if_false,markedInputOK,h,if_true]
    obtain ⟨hq,hn,hm⟩:=header_dimensions q n m a h
    rw [inputAll_exact q n m a w hq hm hn]
    simp only [allN_exact,decide_eq_true_eq]
  · have he:evalTerm headerT ![q,n,m,a,w]=0:=by
      have hn:evalTerm headerT ![q,n,m,a,w]≠1:=fun e=>h ((headerT_exact _ _ _ _ _).1 e)
      have hb:=headerT_bound q n m a w
      omega
    have hf:inputHeaderOK q n m a=false:=by cases hc:inputHeaderOK q n m a <;> simp_all
    simp [he,markedInputOK,hf,z,evalTerm,evalCode]

def payloadSizeFormula : OpenFormula 5:=
  .le (len (.var 4))
    (mul (mul (dimT (.var 2)) (dimT (.var 2))) (len (.var 0)))
def payloadSizeT : Term 5:=testOpen payloadSizeFormula

theorem payloadSize_exact (q n m a w:Nat)(hq:q≠0):
    evalTerm payloadSizeT ![q,n,m,a,w]=1 ↔ sizeNat w≤dim m*dim m*bitlen q :=by
  rw [payloadSizeT,test_one]
  change w.size≤dim m*dim m*q.size ↔ _
  rw [sizeNat_eq_size,size_eq_bitlen q hq]

def pureBodyFormula : OpenFormula 5:=
  .and (.eq chartCheck one)
    (.and (.eq pairAll one)
      (.and (.eq coordinateAll one)
        (.and (.eq rowAll one) (.eq nonzeroCheck one))))
def pureBodyT : Term 5:=testOpen pureBodyFormula

theorem pureBody_exact (q n m a w:Nat)(h:markedInputSem q n m a):
    evalTerm pureBodyT ![q,n,m,a,w]=1 ↔
      PurePoint q n m (readCell q m a) (readWord q m w) :=by
  have hq:q≠0:=by have hq:=h.1;omega
  have hm:m≤a.size:=by rw [←sizeNat_eq_size];exact (legal_dimensions h).2.1
  have hn:n≤a.size:=by rw [←sizeNat_eq_size];exact (legal_dimensions h).1
  rw [pureBodyT,test_one]
  change (evalTerm chartCheck ![q,n,m,a,w]=1 ∧
    evalTerm pairAll ![q,n,m,a,w]=1 ∧
    evalTerm coordinateAll ![q,n,m,a,w]=1 ∧
    evalTerm rowAll ![q,n,m,a,w]=1 ∧
    evalTerm nonzeroCheck ![q,n,m,a,w]=1) ↔ _
  rw [chartCheck_exact _ _ _ _ _ hq,pairAll_exact _ _ _ _ _ hq hm,
      coordinateAll_exact _ _ _ _ _ hq hm,rowAll_exact _ _ _ _ _ hq hm hn,
      nonzeroCheck_exact _ _ _ _ _ hq hm]
  unfold PairConstraints CoordConstraints
  constructor
  · rintro ⟨hc,hp,hs,hr,hnz⟩
    refine ⟨hc,?_,?_,?_,hs.1,hs.2,hr,hnz⟩
    · intro i j hi hj;exact (hp i hi j hj).1
    · intro i j hi hj;exact (hp i hi j hj).2.1
    · intro i j hi hj;exact (hp i hi j hj).2.2
  · intro hW
    exact ⟨hW.chart,fun i hi j hj=>⟨hW.residue i j hi hj,hW.symm i j hi hj,hW.rank i j hi hj⟩,
      ⟨hW.square,hW.cube⟩,hW.rows,hW.nonzero⟩

def dummyT : Term 5:=testOpen (.eq (.var 4) z)
theorem dummyT_exact (q n m a w:Nat):evalTerm dummyT ![q,n,m,a,w]=1 ↔ w=0:=by
  rw [dummyT,test_one]
  rfl

def pureVerifierT : Term 5:=chooseT markedT (chooseT payloadSizeT pureBodyT z) dummyT
def pureVerifierCode : Code 5:=.compose pureVerifierT

theorem pureVerifier_bound (q n m a w:Nat):
    evalCode pureVerifierCode ![q,n,m,a,w]≤1 :=by
  change evalTerm pureVerifierT ![q,n,m,a,w]≤1
  unfold pureVerifierT
  rw [chooseTerm_exact,chooseTerm_exact]
  split
  · exact test_bound (.eq (.var 4) z) _ 
  · split
    · change 0≤1;decide
    · exact test_bound pureBodyFormula _

theorem pureVerifier_exact (q n m a w:Nat):
    evalCode pureVerifierCode ![q,n,m,a,w]=1 ↔ verifyPure q n m a w=true :=by
  change evalTerm pureVerifierT ![q,n,m,a,w]=1 ↔ _
  unfold pureVerifierT verifyPure
  rw [chooseTerm_exact,chooseTerm_exact]
  by_cases h:markedInputOK q n m a=true
  · have he:evalTerm markedT ![q,n,m,a,w]=1:=(markedT_exact _ _ _ _ _).2 h
    simp only [he,one_ne_zero,if_false,h,if_true]
    have hS:= (markedInput_exact q n m a).1 h
    have hq:q≠0:=by have hq:=hS.1;omega
    by_cases hb:sizeNat w≤dim m*dim m*bitlen q
    · have he':evalTerm payloadSizeT ![q,n,m,a,w]=1:=(payloadSize_exact _ _ _ _ _ hq).2 hb
      rw [he',if_neg one_ne_zero,if_pos hb,pureBody_exact q n m a w hS,pure_core_exact]
    · have hn:evalTerm payloadSizeT ![q,n,m,a,w]≠1:=fun he'=>
        hb ((payloadSize_exact _ _ _ _ _ hq).1 he')
      have hB:=test_bound payloadSizeFormula ![q,n,m,a,w]
      have he':evalTerm payloadSizeT ![q,n,m,a,w]=0:=by
        change evalTerm payloadSizeT ![q,n,m,a,w]≤1 at hB
        omega
      rw [he',if_pos rfl,if_neg hb]
      change (0:Nat)=1 ↔ false=true;decide
  · have hf:markedInputOK q n m a=false:=by cases ht:markedInputOK q n m a <;> simp_all
    have hn:evalTerm markedT ![q,n,m,a,w]≠1:=fun e=>h ((markedT_exact _ _ _ _ _).1 e)
    have hB:=markedT_bound q n m a w
    have he:evalTerm markedT ![q,n,m,a,w]=0:=by omega
    rw [he,if_pos rfl,hf]
    simp [dummyT_exact]

/-- All inputs, including malformed ones, have a standard accepted witness
    for this actual formed code. Not yet first-order derivability in PV1. -/
theorem pureVerifier_total (q n m a:Nat):
    ∃ w,evalCode pureVerifierCode ![q,n,m,a,w]=1 :=by
  obtain ⟨w,hw⟩:=pure_verifier_total q n m a
  exact ⟨w,(pureVerifier_exact q n m a w).2 hw⟩

#print axioms markedT_exact
#print axioms pureBody_exact
#print axioms pureVerifier_exact
#print axioms pureVerifier_total
end
end ATG.GeoSISPVVerify1097
