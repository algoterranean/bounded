import GeoCutPVSum1099
import GeoSISPVLocal1097

/-! Exact PV terms for the *untagged* cut-correlation representation.
    A packed bit matrix uses 0 for +1 (same side), 1 for −1.
    Weights are row-major unsigned binary digits; only the upper triangle
    is read, so input symmetry need not itself be verified. -/
namespace ATG.GeoCutPVIncident1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVSums1097
open ATG.GeoSISVerifier1096 ATG.GeoSISLift1095 ATG.GeoCutPVSum1099
noncomputable section
set_option maxHeartbeats 3000000

def cutBit (n w i j:Nat):Nat:=(msp w (i*n+j))%2

def cutBitT {k:Nat}(n w i j:Term k):Term k:=bitT w (add (mul i n) j)

theorem cutBitT_exact {k:Nat}(n w i j:Term k)(x:Args k):
    evalTerm (cutBitT n w i j) x=cutBit (evalTerm n x) (evalTerm w x) (evalTerm i x) (evalTerm j x):=by
  unfold cutBitT bitT
  change evalCode bitCode (fun k=>evalTerm (![w,add (mul i n) j] k) x)=_
  rw [eval_vec2,bitCode_exact]
  rfl

theorem cutBit_bound (n w i j:Nat):cutBit n w i j≤1:=by
  unfold cutBit; omega

theorem eqTerm_exact {k:Nat}(a b:Term k)(x:Args k):
    evalTerm (eqT a b) x=if evalTerm a x=evalTerm b x then 1 else 0:=by
  unfold eqT
  change evalCode eqCode (fun i=>evalTerm (![a,b] i) x)=_
  rw [eval_vec2,eq_exact]

def edgeWeight (q n a i j:Nat):Nat:=if i≤j then readCell q n a i j else readCell q n a j i

def weightT {k:Nat}(q n a i j:Term k):Term k:=
  chooseT (leT i j) (readT q n a i j) (readT q n a j i)

theorem weightT_exact {k:Nat}(q n a i j:Term k)(x:Args k)(hq:evalTerm q x≠0):
    evalTerm (weightT q n a i j) x=edgeWeight (evalTerm q x) (evalTerm n x) (evalTerm a x) (evalTerm i x) (evalTerm j x):=by
  unfold weightT edgeWeight
  rw [chooseTerm_exact,leTerm_exact,readTerm_exact _ _ _ _ _ _ hq,readTerm_exact _ _ _ _ _ _ hq]
  split <;> simp_all

theorem cell_le_word (q n a i j:Nat):readCell q n a i j≤a:=by
  unfold readCell
  exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

theorem edgeWeight_le_word (q n a i j:Nat):edgeWeight q n a i j≤a:=by
  unfold edgeWeight; split <;> apply cell_le_word

def incidentEntry (q n a w i v j:Nat):Nat:=
  if i=j then 0 else if cutBit n w i j=v then edgeWeight q n a i j else 0

def entryT : Term 7:=
  let j:=Term.var 0
  let q:=Term.var 1
  let n:=Term.var 2
  let a:=Term.var 3
  let w:=Term.var 4
  let i:=Term.var 5
  let v:=Term.var 6
  chooseT (eqT i j) z (chooseT (eqT (cutBitT n w i j) v) (weightT q n a i j) z)

theorem entryT_exact (q n a w i v j:Nat)(hq:q≠0):
    evalTerm entryT (push j ![q,n,a,w,i,v])=incidentEntry q n a w i v j:=by
  unfold entryT incidentEntry
  rw [chooseTerm_exact,chooseTerm_exact,eqTerm_exact,eqTerm_exact,cutBitT_exact,weightT_exact (.var 1) (.var 2) (.var 3) (.var 5) (.var 0) (push j ![q,n,a,w,i,v]) (by change q≠0; exact hq)]
  change (if (if i=j then 1 else 0)=0 then
      (if (if cutBit n w i j=v then 1 else 0)=0 then 0 else edgeWeight q n a i j) else 0)=_
  by_cases he:i=j <;> by_cases hv:cutBit n w i j=v <;> simp [he,hv]

theorem incidentEntry_le (q n a w i v j:Nat):incidentEntry q n a w i v j≤a:=by
  unfold incidentEntry
  split
  · omega
  · split
    · exact edgeWeight_le_word _ _ _ _ _
    · omega

def incidentSum (q n a w i v:Nat):Nat:=sumN n (incidentEntry q n a w i v)

def incidentCode : Code 6:=.compose (sumT entryT (.var 2) (.var 1)
  (mul (succ (.var 1)) (succ (.var 2))))

theorem incidentCode_exact (q n a w i v:Nat)(hq:q≠0)(hn:n≤a.size):
    evalCode incidentCode ![q,n,a,w,i,v]=incidentSum q n a w i v:=by
  change evalTerm (sumT entryT (.var 2) (.var 1) (mul (succ (.var 1)) (succ (.var 2)))) ![q,n,a,w,i,v]=_
  have hu:sumN n (fun j=>evalTerm entryT (push j ![q,n,a,w,i,v]))<(n+1)*(a+1):=by
    have hb:=sumN_le_product n a (fun j=>evalTerm entryT (push j ![q,n,a,w,i,v]))
      (fun j _=>by change evalTerm entryT (push j ![q,n,a,w,i,v])≤a; rw [entryT_exact _ _ _ _ _ _ _ hq]; exact incidentEntry_le _ _ _ _ _ _ _)
    calc
      _ ≤ n*a:=hb
      _ < (n+1)*(a+1):=by rw [Nat.succ_mul,Nat.mul_succ]; omega
  rw [sumT_unmodded entryT (.var 2) (.var 1) (mul (succ (.var 1)) (succ (.var 2))) ![q,n,a,w,i,v] hn hu]
  unfold incidentSum
  exact sum_congr (fun j _=>entryT_exact _ _ _ _ _ _ _ hq)

#print axioms incidentCode_exact
end
end ATG.GeoCutPVIncident1099
