import GeoCutPVCorr1099

/-! A concrete nonnegative integer cost on sign assignments, and a
    formed single-sign flip preserving a polynomial-bit candidate bound. -/
namespace ATG.GeoCutPVCost1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.BinaryPVComprehension ATG.BinaryPVComprehensionExact
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVSums1097 ATG.GeoSISLift1095
open ATG.GeoCutPVSum1099 ATG.GeoCutPVIncident1099 ATG.GeoCutPVVerify1099 ATG.GeoCutPVCorr1099
noncomputable section
set_option maxHeartbeats 3000000

def costEntry (q n a s k:Nat):Nat:=
  let i:=k/n; let j:=k%n
  if i<j ∧ signBit s i=signBit s j then edgeWeight q n a i j else 0

def costEntryT : Term 5:=
  let i:=divT (.var 0) (.var 2)
  let j:=modT (.var 0) (.var 2)
  chooseT (mul (leT (succ i) j) (eqT (bitT (.var 4) i) (bitT (.var 4) j)))
    (weightT (.var 1) (.var 2) (.var 3) i j) z

theorem costEntry_exact (q n a s k:Nat)(hq:q≠0):evalTerm costEntryT (push k ![q,n,a,s])=costEntry q n a s k:=by
  unfold costEntryT costEntry
  rw [chooseTerm_exact,weightT_exact (.var 1) (.var 2) (.var 3) (divT (.var 0) (.var 2)) (modT (.var 0) (.var 2)) _ (by change q≠0; exact hq)]
  have he:evalTerm (mul (leT (succ (divT (.var 0) (.var 2))) (modT (.var 0) (.var 2)))
    (eqT (bitT (.var 4) (divT (.var 0) (.var 2))) (bitT (.var 4) (modT (.var 0) (.var 2))))) (push k ![q,n,a,s])=
      (if k/n+1≤k%n then 1 else 0)*(if signBit s (k/n)=signBit s (k%n) then 1 else 0):=by
    change evalTerm (leT (succ (divT (.var 0) (.var 2))) (modT (.var 0) (.var 2))) _ *
      evalTerm (eqT (bitT (.var 4) (divT (.var 0) (.var 2))) (bitT (.var 4) (modT (.var 0) (.var 2)))) _=_
    rw [leTerm_exact,eqTerm_exact,bitT_sem,bitT_sem]
    change (if evalTerm (divT (.var 0) (.var 2)) (push k ![q,n,a,s])+1≤evalTerm (modT (.var 0) (.var 2)) _ then 1 else 0)*
      (if signBit s (evalTerm (divT (.var 0) (.var 2)) _) = signBit s (evalTerm (modT (.var 0) (.var 2)) _) then 1 else 0)=_
    rw [divTerm_sem,modTerm_exact]; rfl
  rw [he,divTerm_sem,modTerm_exact]
  change (if (if k/n+1≤k%n then 1 else 0)*(if signBit s (k/n)=signBit s (k%n) then 1 else 0)=0 then 0 else edgeWeight q n a (k/n) (k%n))=_
  by_cases h:k/n<k%n <;> by_cases heq:signBit s (k/n)=signBit s (k%n) <;> simp [h,heq,show k/n+1≤k%n↔k/n<k%n by omega]

theorem costEntry_le (q n a s k:Nat):costEntry q n a s k≤a:=by
  unfold costEntry; dsimp only; split
  · exact edgeWeight_le_word _ _ _ _ _
  · omega

def costVal (q n a s:Nat):Nat:=sumN (n*n) (costEntry q n a s)

def costBoundT {k:Nat}(n a:Term k):Term k:=mul (succ (mul n n)) (succ a)
def costCode : Code 4:=.compose (sumT costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2)))

theorem legal_square_clock {q n a:Nat}(h:LegalCut q n a):n*n≤a.size:=by
  have hs:=Nat.size_pos.mpr (Nat.pos_of_ne_zero h.1)
  have hm:n*n≤n*n*q.size:=by simpa using Nat.mul_le_mul_left (n*n) hs
  have ha:=h.2.2
  omega

theorem costCode_exact (q n a s:Nat)(h:LegalCut q n a):evalCode costCode ![q,n,a,s]=costVal q n a s:=by
  change evalTerm (sumT costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2))) ![q,n,a,s]=_
  have hu:sumN (n*n) (fun j=>evalTerm costEntryT (push j ![q,n,a,s]))<(n*n+1)*(a+1):=by
    have hb:=sumN_le_product (n*n) a (fun j=>evalTerm costEntryT (push j ![q,n,a,s]))
      (fun j _=>by change evalTerm costEntryT (push j ![q,n,a,s])≤a; rw [costEntry_exact _ _ _ _ _ h.1]; exact costEntry_le _ _ _ _ _)
    calc
      _≤n*n*a:=hb
      _<(n*n+1)*(a+1):=by rw [Nat.succ_mul,Nat.mul_succ]; omega
  rw [sumT_unmodded costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2)) ![q,n,a,s] (legal_square_clock h) hu]
  exact sum_congr (fun j _=>costEntry_exact _ _ _ _ _ h.1)

theorem costCode_bounded (q n a s:Nat)(h:LegalCut q n a):evalCode costCode ![q,n,a,s]<(n*n+1)*(a+1):=by
  rw [costCode_exact _ _ _ _ h]
  calc
    _≤n*n*a:=sumN_le_product _ _ _ (fun j _=>costEntry_le _ _ _ _ _)
    _<(n*n+1)*(a+1):=by rw [Nat.succ_mul,Nat.mul_succ]; omega

/-- Packed sign flip on an actual input-clock; bits at index ≥ clock length
    are discarded. These never affect legal graph coordinates. -/
def flipBitT : Term 3:=chooseT (eqT (.var 0) (.var 1)) (notT (bitT (.var 2) (.var 0))) (bitT (.var 2) (.var 0))
def flipBitCode : Code 3:=.compose flipBitT

theorem flipBit_exact (j i s:Nat):evalCode flipBitCode (push j ![i,s])=if j=i then 1-signBit s j else signBit s j:=by
  change evalTerm (chooseT (eqT (.var 0) (.var 1)) (notT (bitT (.var 2) (.var 0))) (bitT (.var 2) (.var 0))) _=_
  rw [chooseTerm_exact,eqTerm_exact,bitT_sem]
  change (if (if j=i then 1 else 0)=0 then signBit s j else evalCode notCode (fun _=>evalTerm (bitT (.var 2) (.var 0)) (push j ![i,s])))=_
  rw [bitT_sem,not_exact]
  change (if (if j=i then 1 else 0)=0 then signBit s j else (if signBit s j=0 then 1 else 0))=_
  have hb:signBit s j≤1:=by unfold signBit; omega
  by_cases he:j=i
  · subst j
    simp only [if_pos rfl,if_neg (by decide:1≠0)]
    rcases (show signBit s i=0∨signBit s i=1 by omega) with hv|hv <;> simp [hv]
  · simp [he]

theorem flipBit_bound (j i s:Nat):evalCode flipBitCode (push j ![i,s])≤1:=by
  rw [flipBit_exact]; have hb:signBit s j≤1:=by unfold signBit; omega
  split <;> omega

def flipCode : Code 3:=packedCode flipBitCode

theorem flipCode_size (a i s:Nat):(evalCode flipCode (push a ![i,s])).size≤a.size:=by
  unfold flipCode
  rw [packed_exact _ _ (fun j=>flipBit_bound j i s)]
  exact Nat.size_le.mpr (packed_lt _ _ (fun j=>flipBit_bound j i s) _)

theorem flipCode_bit (a i s j:Nat)(hj:j<a.size):signBit (evalCode flipCode (push a ![i,s])) j=if j=i then 1-signBit s j else signBit s j:=by
  have h:=packed_bit_exact flipBitCode ![i,s] (fun k=>flipBit_bound k i s) a j
  rw [rawBit_numeric,flipBit_exact] at h
  change (signBit (evalCode flipCode (push a ![i,s])) j=1↔j<a.size∧(if j=i then 1-signBit s j else signBit s j)=1) at h
  have hb:signBit (evalCode flipCode (push a ![i,s])) j≤1:=by unfold signBit; omega
  have hc:signBit s j≤1:=by unfold signBit; omega
  simp only [hj,true_and] at h
  split <;> simp_all <;> omega

#print axioms costCode_exact
#print axioms costCode_bounded
#print axioms flipCode_bit
end
end ATG.GeoCutPVCost1099
