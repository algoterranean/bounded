import GeoCutPVVerify1099
import BinaryPVComprehensionExact

/-! Actual intrinsic PV packed outer product of a sign word. This builds
    the matrix witness, rather than assuming it is already represented. -/
namespace ATG.GeoCutPVCorr1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.BinaryPVComprehension ATG.BinaryPVComprehensionExact
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVSums1097
open ATG.GeoCutPVIncident1099 ATG.GeoCutPVVerify1099
open ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 3000000

def signBit (s i:Nat):Nat:=(msp s i)%2

theorem bitT_sem {k:Nat}(s i:Term k)(x:Args k):evalTerm (bitT s i) x=signBit (evalTerm s x) (evalTerm i x):=by
  unfold bitT; change evalCode bitCode (fun j=>evalTerm (![s,i] j) x)=_
  rw [eval_vec2,bitCode_exact]; rfl

theorem divTerm_sem {k:Nat}(a b:Term k)(x:Args k):evalTerm (divT a b) x=evalTerm a x/evalTerm b x:=by
  unfold divT
  rw [chooseTerm_exact]
  change (if evalTerm b x=0 then 0 else evalCode (ATG.BinaryPVBisectionWitness1071.witness divTest)
    (fun j=>evalTerm (![succ a,a,b] j) x))=_
  rw [eval_vec3]
  change (if evalTerm b x=0 then 0 else evalCode (ATG.BinaryPVBisectionWitness1071.witness divTest)
    ![evalTerm a x+1,evalTerm a x,evalTerm b x])=_
  by_cases h:evalTerm b x=0
  · simp [h]
  · rw [if_neg h]
    exact divWitness_exact _ _ (Nat.pos_of_ne_zero h)

def pairSignT : Term 3:=chooseT (leT (succ (.var 0)) (mul (.var 1) (.var 1)))
  (modT (add (bitT (.var 2) (divT (.var 0) (.var 1))) (bitT (.var 2) (modT (.var 0) (.var 1)))) two) z

def pairSignCode : Code 3:=.compose pairSignT

theorem pairSign_exact (k n s:Nat):evalCode pairSignCode (push k ![n,s])=
    if k<n*n then (signBit s (k/n)+signBit s (k%n))%2 else 0:=by
  change evalTerm (chooseT (leT (succ (.var 0)) (mul (.var 1) (.var 1)))
    (modT (add (bitT (.var 2) (divT (.var 0) (.var 1))) (bitT (.var 2) (modT (.var 0) (.var 1)))) two) z) _=_
  rw [chooseTerm_exact,leTerm_exact,modTerm_exact]
  have he:evalTerm (add (bitT (.var 2) (divT (.var 0) (.var 1))) (bitT (.var 2) (modT (.var 0) (.var 1)))) (push k ![n,s])=
      signBit s (k/n)+signBit s (k%n):=by
    change evalTerm (bitT (.var 2) (divT (.var 0) (.var 1))) _+evalTerm (bitT (.var 2) (modT (.var 0) (.var 1))) _=_
    rw [bitT_sem,bitT_sem,divTerm_sem,modTerm_exact]; rfl
  rw [he]
  change (if (if k+1≤n*n then 1 else 0)=0 then 0 else (signBit s (k/n)+signBit s (k%n))%2)=_
  by_cases hk:k<n*n <;> simp [show k+1≤n*n↔k<n*n by omega,hk]

theorem pairSign_bound (k n s:Nat):evalCode pairSignCode (push k ![n,s])≤1:=by
  rw [pairSign_exact]; split <;> omega

def corrCode : Code 3:=.compose (.app (packedCode pairSignCode) ![.var 1,.var 0,.var 2])

theorem corrCode_eval (n a s:Nat):evalCode corrCode ![n,a,s]=evalCode (packedCode pairSignCode) (push a ![n,s]):=by
  change evalCode (packedCode pairSignCode) (fun j=>evalTerm (![.var 1,.var 0,.var 2] j) ![n,a,s])=_
  rw [eval_vec3]; rfl

theorem packed_freeze {k:Nat}(p:Code (k+1))(x:Args k)(b:Nat)
    (h:∀ j,b≤j→evalCode p (push j x)=0)(l:Nat):packed p x l=packed p x (min l b):=by
  induction l with
  | zero=>simp
  | succ l ih=>
    by_cases hl:l<b
    · rw [Nat.min_eq_left (by omega : l+1≤b)]
    · rw [packed,h l (by omega),zero_mul,add_zero,ih,Nat.min_eq_right (by omega : b≤l),Nat.min_eq_right (by omega : b≤l+1)]

theorem corrCode_size (n a s:Nat): (evalCode corrCode ![n,a,s]).size≤n*n:=by
  rw [corrCode_eval,packed_exact _ _ (fun j=>pairSign_bound j n s),packed_freeze pairSignCode ![n,s] (n*n) (fun j hj=>by rw [pairSign_exact,if_neg (by omega)])]
  apply Nat.size_le.mpr
  exact (packed_lt pairSignCode ![n,s] (fun j=>pairSign_bound j n s) _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))

theorem corrCode_bit (n a s i j:Nat)(ha:n*n≤a.size)(hi:i<n)(hj:j<n):
    cutBit n (evalCode corrCode ![n,a,s]) i j=(signBit s i+signBit s j)%2:=by
  have hn:0<n:=by omega
  have hl:i*n+j<n*n:=by
    have hh: (i+1)*n≤n*n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  rw [corrCode_eval]
  have h:=packed_bit_exact pairSignCode ![n,s] (fun k=>pairSign_bound k n s) a (i*n+j)
  rw [rawBit_numeric,pairSign_exact,if_pos hl] at h
  have hdiv:(i*n+j)/n=i:=by rw [Nat.mul_comm i n,Nat.mul_add_div (by omega : 0<n),Nat.div_eq_of_lt hj,add_zero]
  have hmod:(i*n+j)%n=j:=by rw [Nat.mul_comm i n,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  rw [hdiv,hmod] at h
  have hb:=cutBit_bound n (evalCode (packedCode pairSignCode) (push a ![n,s])) i j
  unfold cutBit at hb ⊢
  have hR:(signBit s i+signBit s j)%2≤1:=by omega
  simp only [show i*n+j<a.size by omega,true_and] at h
  omega

theorem corrCode_rank (n a s:Nat)(ha:n*n≤a.size):RankBits n (evalCode corrCode ![n,a,s]):=by
  refine ⟨corrCode_size n a s,?_⟩
  intro i hi j hj
  rw [corrCode_bit n a s i j ha hi hj,corrCode_bit n a s 0 i ha (by omega) hi,
    corrCode_bit n a s 0 j ha (by omega) hj]
  have h0:signBit s 0≤1:=by unfold signBit; omega
  have h1:signBit s i≤1:=by unfold signBit; omega
  have h2:signBit s j≤1:=by unfold signBit; omega
  omega

#print axioms corrCode_bit
#print axioms corrCode_rank
end
end ATG.GeoCutPVCorr1099
