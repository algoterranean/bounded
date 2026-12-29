import CheckArithmetic
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVNamedPower
open ATG.NativeSharpCode2428 G2428
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def ltT {n} (a b : Term n) : Term n := leT (succ a) b

theorem lt_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (ltT a b) x=boolNum (evalTerm a x<evalTerm b x) := by
 unfold ltT leT
 change evalCode leCode (fun j=>evalTerm (![succ a,b] j) x)=_
 rw [eval_vec2,le_exact,boolNum_if]
 change (if evalTerm a x+1≤evalTerm b x then 1 else 0)=_
 congr 1

theorem leTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (leT a b) x=boolNum (evalTerm a x≤evalTerm b x) := by
 unfold leT
 change evalCode leCode (fun j=>evalTerm (![a,b] j) x)=_
 rw [eval_vec2,le_exact,boolNum_if]
 split <;> simp_all

theorem chooseTerm_exact {n} (q a b : Term n) (x : Args n) :
 evalTerm (chooseT q a b) x=(if evalTerm q x=0 then evalTerm b x else evalTerm a x) := by
 unfold chooseT
 change evalCode chooseCode (fun j=>evalTerm (![q,a,b] j) x)=_
 rw [eval_vec3,choose_exact]

theorem andTerm_exact {n} (a b : Term n) (x : Args n) (P Q : Prop)
 (ha : evalTerm a x=boolNum P) (hb : evalTerm b x=boolNum Q) :
 evalTerm (andT a b) x=boolNum (P∧Q) := by
 change evalTerm a x*evalTerm b x=_
 rw [ha,hb]
 by_cases hp:P <;> by_cases hq:Q <;> simp [boolNum_if,hp,hq]

theorem notTerm_exact {n} (a : Term n) (x : Args n) (P : Prop)
 (ha : evalTerm a x=boolNum P) :
 evalTerm (notT a) x=boolNum (¬P) := by
 change evalCode notCode (fun _=>evalTerm a x)=_
 rw [not_exact,ha]
 by_cases hp:P <;> simp [boolNum_if,hp]

theorem chooseBool_exact {n} (q a b : Term n) (x : Args n) (P Q R : Prop)
 (hq : evalTerm q x=boolNum P) (ha : evalTerm a x=boolNum Q) (hb : evalTerm b x=boolNum R) :
 evalTerm (chooseT q a b) x=boolNum (if P then Q else R) := by
 rw [chooseTerm_exact,hq,ha,hb]
 by_cases hp:P <;> simp [boolNum_if,hp]

/-- Actual formed bounded universal check via selecting a failing index
in the binary length of clock. Its numeric value is never enumerated. -/
def allT {n} (clock : Term n) (row : Term (n+1)) : Term n :=
 notT (searchTerm (.compose (notT row)) clock)

theorem allTerm_exact {n} (clock : Term n) (row : Term (n+1)) (x : Args n)
 (P : Nat→Prop) (hr : ∀ i<G2420.bits (evalTerm clock x),evalTerm row (push i x)=boolNum (P i)) :
 evalTerm (allT clock row) x=boolNum (∀ i<G2420.bits (evalTerm clock x),P i) := by
 unfold allT
 change evalCode notCode (fun _=>evalTerm (searchTerm (.compose (notT row)) clock) x)=_
 rw [not_exact,searchTerm_exact,size_bits]
 let p : Code (n+1):=.compose (notT row)
 let k:=G2420.bits (evalTerm clock x)
 have hz : selectStage p x k=0 ↔ ∀ i<k,P i := by
   rw [(selectStage_spec p x k).2.1]
   constructor
   · intro hf i hi
     by_contra hn
     apply hf
     refine ⟨i,hi,?_⟩
     change evalTerm (notT row) (push i x)≠0
     rw [notTerm_exact row _ _ (hr i hi)]
     simp [boolNum_if,hn]
   · intro hh ⟨i,hi,hn⟩
     apply hn
     change evalTerm (notT row) (push i x)=0
     rw [notTerm_exact row _ _ (hr i hi)]
     simp [boolNum_if,hh i hi]
 change (if selectStage p x k=0 then 1 else 0)=_
 rw [boolNum_if]
 by_cases h : ∀ i<k,P i
 · rw [if_pos (hz.mpr h),if_pos h]
 · rw [if_neg (fun he=>h (hz.mp he)),if_neg h]

def argReplace {n} (v : Term (n+1)) (t : Term (n+1)) : Term (n+1) :=
 substTerm (Fin.cases v (fun j=>.var j.succ)) t

theorem argReplace_exact {n} (v t : Term (n+1)) (x : Args n) (w : Nat) :
 evalTerm (argReplace v t) (push w x)=evalTerm t (push (evalTerm v (push w x)) x) := by
 rw [argReplace,eval_subst]
 congr 1
 funext j
 cases j using Fin.cases <;>rfl

def argsTwo {n m} (a b : Term m) (r : Fin n→Term m) (t : Term (n+2)) : Term m :=
 substTerm (Fin.cases a (Fin.cases b r)) t

theorem argsTwo_exact {n m} (a b : Term m) (r : Fin n→Term m) (t : Term (n+2)) (x : Args m) :
 evalTerm (argsTwo a b r t) x=evalTerm t (push (evalTerm a x) (push (evalTerm b x) (fun j=>evalTerm (r j) x))) := by
 rw [argsTwo,eval_subst]
 congr 1
 funext j
 cases j using Fin.cases
 · rfl
 · rename_i k;cases k using Fin.cases <;>rfl

#print axioms lt_exact
#print axioms allTerm_exact
#print axioms argsTwo_exact
end
end G2436
