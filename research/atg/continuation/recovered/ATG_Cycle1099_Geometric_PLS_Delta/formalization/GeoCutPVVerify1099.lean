import GeoCutPVIncident1099

/-! Formed bounded verifier of a native untagged cut correlation matrix.
    All checks iterate only over supplied bit-length clocks; no external
    rank, optimization, or local-search primitive is introduced. -/
namespace ATG.GeoCutPVVerify1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVSums1097
open ATG.GeoSISPVForall1097
open ATG.GeoSISPVLocal1097 (nz_iff_one)
open ATG.GeoCutPVIncident1099
noncomputable section
set_option maxHeartbeats 3000000

def LegalCut (q n a:Nat):Prop:=q≠0 ∧ 0<n ∧ a.size=n*n*q.size+1

instance (q n a:Nat):Decidable (LegalCut q n a):=by unfold LegalCut; infer_instance

def legalT : Term 4:=mul (nzT (.var 0))
  (mul (nzT (.var 1)) (eqT (len (.var 2))
    (succ (mul (mul (.var 1) (.var 1)) (len (.var 0))))))

theorem legal_clock {q n a:Nat}(h:LegalCut q n a):n≤a.size:=by
  have hs : 0<q.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h.1)
  have hn : n≤n*n := by
    simpa using Nat.mul_le_mul_left n h.2.1
  have hq : n*n≤n*n*q.size:=by
    simpa using Nat.mul_le_mul_left (n*n) hs
  have hA:=h.2.2
  omega

theorem legalT_exact (q n a w:Nat):evalTerm legalT ![q,n,a,w]=1↔LegalCut q n a:=by
  unfold legalT LegalCut
  change evalTerm (nzT (.var 0)) ![q,n,a,w] *
    (evalTerm (nzT (.var 1)) ![q,n,a,w] * evalTerm (eqT (len (.var 2))
      (succ (mul (mul (.var 1) (.var 1)) (len (.var 0))))) ![q,n,a,w])=1 ↔ _
  rw [eqTerm_exact]
  change (evalCode nzCode (fun _=>q))*(evalCode nzCode (fun _=>n)*
    (if a.size=n*n*q.size+1 then 1 else 0))=1↔_
  rw [nz_exact,nz_exact]
  by_cases hq:q=0 <;> by_cases hn:n=0 <;> by_cases hA:a.size=n*n*q.size+1 <;> simp_all [Nat.pos_iff_ne_zero]

theorem legalT_bound (q n a w:Nat):evalTerm legalT ![q,n,a,w]≤1:=by
  unfold legalT
  change evalTerm (nzT (.var 0)) ![q,n,a,w] *
    (evalTerm (nzT (.var 1)) ![q,n,a,w] * evalTerm (eqT (len (.var 2))
      (succ (mul (mul (.var 1) (.var 1)) (len (.var 0))))) ![q,n,a,w])≤1
  rw [eqTerm_exact]
  change (evalCode nzCode (fun _=>q))*(evalCode nzCode (fun _=>n)*
    (if a.size=n*n*q.size+1 then 1 else 0))≤1
  rw [nz_exact,nz_exact]
  split <;> split <;> split <;> decide

/-- Column gauge is fixed implicitly by all diagonal/outer-product equations. -/
def RankBits (n w:Nat):Prop:=w.size≤n*n ∧
  ∀ i,i<n→∀ j,j<n→cutBit n w i j=(cutBit n w 0 i+cutBit n w 0 j)%2

def pairT : Term 6:=
  let j:=Term.var 0
  let i:=Term.var 1
  let n:=Term.var 3
  let w:=Term.var 5
  eqT (cutBitT n w i j) (modT (add (cutBitT n w z i) (cutBitT n w z j)) two)

theorem pairT_exact (q n a w i j:Nat):evalTerm pairT (push j (push i ![q,n,a,w]))=1↔
    cutBit n w i j=(cutBit n w 0 i+cutBit n w 0 j)%2:=by
  unfold pairT
  rw [eqTerm_exact,cutBitT_exact,modTerm_exact]
  rw [show evalTerm (add (cutBitT (.var 3) (.var 5) z (.var 1)) (cutBitT (.var 3) (.var 5) z (.var 0))) (push j (push i ![q,n,a,w])) =
      cutBit n w 0 i+cutBit n w 0 j by change evalTerm (cutBitT (.var 3) (.var 5) z (.var 1)) _ + evalTerm (cutBitT (.var 3) (.var 5) z (.var 0)) _ = _; rw [cutBitT_exact,cutBitT_exact]; rfl]
  change (if cutBit n w i j=(cutBit n w 0 i+cutBit n w 0 j)%2 then 1 else 0)=1↔_
  split <;> simp_all

theorem pairT_bound (q n a w i j:Nat):evalTerm pairT (push j (push i ![q,n,a,w]))≤1:=by
  unfold pairT; rw [eqTerm_exact]; split <;> decide

def rankRowsT : Term 5:=allT pairT (.var 3) (.var 2)
def rankAllT : Term 4:=allT rankRowsT (.var 2) (.var 1)
def rankT : Term 4:=mul (leT (len (.var 3)) (mul (.var 1) (.var 1))) rankAllT

theorem rankRows_exact (q n a w i:Nat)(hn:n≤a.size):
    evalTerm rankRowsT (push i ![q,n,a,w])=1↔∀ j,j<n→
      cutBit n w i j=(cutBit n w 0 i+cutBit n w 0 j)%2:=by
  unfold rankRowsT; rw [allT_exact]
  change (n≤a.size ∧ ∀ j,j<n→evalTerm pairT (push j (push i ![q,n,a,w]))≠0)↔_
  simp only [hn,true_and]
  constructor
  · intro h j hj
    exact (pairT_exact _ _ _ _ _ _).mp ((nz_iff_one (pairT_bound _ _ _ _ _ _)).mp (h j hj))
  · intro h j hj
    exact (nz_iff_one (pairT_bound _ _ _ _ _ _)).mpr ((pairT_exact _ _ _ _ _ _).mpr (h j hj))

theorem rankAll_exact (q n a w:Nat)(hn:n≤a.size):evalTerm rankAllT ![q,n,a,w]=1↔
    ∀ i,i<n→∀ j,j<n→cutBit n w i j=(cutBit n w 0 i+cutBit n w 0 j)%2:=by
  unfold rankAllT; rw [allT_exact]
  change (n≤a.size ∧ ∀ i,i<n→evalTerm rankRowsT (push i ![q,n,a,w])≠0)↔_
  simp only [hn,true_and]
  constructor
  · intro h i hi
    exact (rankRows_exact _ _ _ _ _ hn).mp ((nz_iff_one (allT_bound _ _ _ _)).mp (h i hi))
  · intro h i hi
    exact (nz_iff_one (allT_bound _ _ _ _)).mpr ((rankRows_exact _ _ _ _ _ hn).mpr (h i hi))

theorem rankT_exact (q n a w:Nat)(hn:n≤a.size):evalTerm rankT ![q,n,a,w]=1↔RankBits n w:=by
  unfold rankT RankBits
  change evalTerm (leT (len (.var 3)) (mul (.var 1) (.var 1))) ![q,n,a,w]*evalTerm rankAllT ![q,n,a,w]=1↔_
  rw [leTerm_exact]
  change (if w.size≤n*n then 1 else 0)*evalTerm rankAllT ![q,n,a,w]=1↔_
  by_cases h:w.size≤n*n <;> simp [h,rankAll_exact _ _ _ _ hn]

def localRowT : Term 5:=leT (.app incidentCode ![.var 1,.var 2,.var 3,.var 4,.var 0,z])
  (.app incidentCode ![.var 1,.var 2,.var 3,.var 4,.var 0,one])
def localT : Term 4:=allT localRowT (.var 2) (.var 1)
def LocalBits (q n a w:Nat):Prop:=∀ i,i<n→incidentSum q n a w i 0≤ incidentSum q n a w i 1

theorem localRow_exact (q n a w i:Nat)(hq:q≠0)(hn:n≤a.size):
    evalTerm localRowT (push i ![q,n,a,w])=1↔incidentSum q n a w i 0≤ incidentSum q n a w i 1:=by
  unfold localRowT
  rw [leTerm_exact]
  change (if evalCode incidentCode (fun j=>evalTerm (![.var 1,.var 2,.var 3,.var 4,.var 0,z] j) (push i ![q,n,a,w]))≤
      evalCode incidentCode (fun j=>evalTerm (![.var 1,.var 2,.var 3,.var 4,.var 0,one] j) (push i ![q,n,a,w])) then 1 else 0)=1↔_
  rw [eval_vec6,eval_vec6]
  change (if evalCode incidentCode ![q,n,a,w,i,0]≤evalCode incidentCode ![q,n,a,w,i,1] then 1 else 0)=1↔_
  rw [incidentCode_exact _ _ _ _ _ _ hq hn,incidentCode_exact _ _ _ _ _ _ hq hn]
  split <;> simp_all

theorem localRow_bound (q n a w i:Nat):evalTerm localRowT (push i ![q,n,a,w])≤1:=by
  unfold localRowT; rw [leTerm_exact]; split <;> decide

theorem localT_exact (q n a w:Nat)(hq:q≠0)(hn:n≤a.size):evalTerm localT ![q,n,a,w]=1↔LocalBits q n a w:=by
  unfold localT LocalBits; rw [allT_exact]
  change (n≤a.size ∧ ∀ i,i<n→evalTerm localRowT (push i ![q,n,a,w])≠0)↔_
  simp only [hn,true_and]
  constructor
  · intro h i hi
    exact (localRow_exact _ _ _ _ _ hq hn).mp ((nz_iff_one (localRow_bound _ _ _ _ _)).mp (h i hi))
  · intro h i hi
    exact (nz_iff_one (localRow_bound _ _ _ _ _)).mpr ((localRow_exact _ _ _ _ _ hq hn).mpr (h i hi))

def cutVerifierCode : Code 4:=.compose (chooseT legalT (mul rankT localT) (eqT (.var 3) z))

theorem cutVerifier_exact (q n a w:Nat):evalCode cutVerifierCode ![q,n,a,w]=1↔
    if LegalCut q n a then RankBits n w∧LocalBits q n a w else w=0:=by
  classical
  change evalTerm (chooseT legalT (mul rankT localT) (eqT (.var 3) z)) ![q,n,a,w]=1↔_
  rw [chooseTerm_exact,eqTerm_exact]
  change (if evalTerm legalT ![q,n,a,w]=0 then (if w=0 then 1 else 0) else
    evalTerm rankT ![q,n,a,w]*evalTerm localT ![q,n,a,w])=1↔_
  by_cases h:LegalCut q n a
  · have he:evalTerm legalT ![q,n,a,w]=1:=(legalT_exact _ _ _ _).mpr h
    rw [if_pos h,he,if_neg (by decide:1≠0),mul_eq_one,rankT_exact _ _ _ _ (legal_clock h),localT_exact _ _ _ _ h.1 (legal_clock h)]
  · have he:evalTerm legalT ![q,n,a,w]=0:=by
      have hn : evalTerm legalT ![q,n,a,w]≠1:=fun e=>h ((legalT_exact _ _ _ _).mp e)
      have hb:=legalT_bound q n a w
      omega
    rw [if_neg h,he,if_pos rfl]
    split <;> simp_all

#print axioms cutVerifier_exact
end
end ATG.GeoCutPVVerify1099
