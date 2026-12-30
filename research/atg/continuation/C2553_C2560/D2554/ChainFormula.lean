import FormedPack
import LiteralChain
namespace D2554.ChainFormula
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal
noncomputable section

/-- Literal sharp verification of a dependent stream: earlier proof
    fragments are read from the exact packed prefix (not a separately
    assumed selection map). R is the actual formed local row checker. -/
def chainAt {n:Nat} (R:Code 4)(w x p s:Term n):Form n :=
  .and (.le (succ p) (quota w x))
    (.all (.imp (.le (succ (.var 0)) (len (weaken x)))
      (.eq (.app R ![.var 0, priorIndex (weaken w) (weaken x) (.var 0) (weaken p),
        digitIndex (weaken w) (weaken x) (.var 0) (weaken p),weaken s]) one)))

/-- Actual strict bounded-existential formula: context x,source,width,
    target. Saturation at target uses the formed length-clipped clock. -/
def signedTable (R:Code 4):Form 4 := .some (.and
  (.le (.var 0) (quota (.var 3) (.var 4)))
  (chainAt R (.var 3) (indexClockT (.var 4) (len (.var 1))) (.var 0) (.var 2)))

theorem chainAt_standard {n:Nat}(R:Code 4)(w x p s:Term n)(env:Args n) :
  Holds standardStructure env (chainAt R w x p s) ↔
    D2554.ChainCheck (2^(evalTerm w env).size) (G2420.bits (evalTerm x env))
      (evalTerm p env) (fun i q r=>evalCode R ![i,q,r,evalTerm s env]=1) := by
  simp only [chainAt,Holds,standard_value]
  constructor
  · rintro ⟨hb,hr⟩
    refine ⟨?_,?_⟩
    · rw [quota_exact] at hb
      change evalTerm p env+1≤_ at hb
      omega
    · intro i hi
      change Nat at i
      have harg:(i+1)≤(evalTerm x env).size := by rw [size_bits];omega
      have hh:=hr i (by
        change i+1≤(evalTerm (weaken x) (extend i env)).size
        have e:=value_weaken standardStructure x env i
        simp only [standard_value] at e
        rw [e]
        exact harg)
      have hv: (evalTerm (weaken x) (extend i env)).size=(evalTerm x env).size := by
        have e:=value_weaken standardStructure x env i
        simp only [standard_value] at e
        rw [e]
      have hp : evalTerm (.var 0 : Term (n+1)) (extend i env)≤(evalTerm (weaken x) (extend i env)).size := by
        rw [hv];exact Nat.le_of_lt harg
      have app:=app4_value standardStructure (extend i env) R (.var 0)
        (priorIndex (weaken w) (weaken x) (.var 0) (weaken p))
        (digitIndex (weaken w) (weaken x) (.var 0) (weaken p)) (weaken s)
      simp only [standard_value] at app
      rw [app,priorIndex_exact _ _ _ _ _ hp,digitIndex_exact _ _ _ _ _ hp] at hh
      have ew:=value_weaken standardStructure w env i
      have ep:=value_weaken standardStructure p env i
      have es:=value_weaken standardStructure s env i
      simp only [standard_value] at ew ep es
      simpa [ew,ep,es,evalTerm,push,extend,one,succ,z,evalCode] using hh
  · rintro ⟨hb,hr⟩
    refine ⟨?_,?_⟩
    · rw [quota_exact]
      exact Nat.succ_le_of_lt hb
    · intro i hi
      change Nat at i
      have ex:=value_weaken standardStructure x env i
      have ew:=value_weaken standardStructure w env i
      have ep:=value_weaken standardStructure p env i
      have es:=value_weaken standardStructure s env i
      simp only [standard_value] at ex ew ep es
      change i+1≤(evalTerm (weaken x) (extend i env)).size at hi
      rw [ex,size_bits] at hi
      have hp : evalTerm (.var 0 : Term (n+1)) (extend i env)≤(evalTerm (weaken x) (extend i env)).size := by
        rw [ex,size_bits];exact Nat.le_of_lt hi
      have hh:=hr i hi
      have app:=app4_value standardStructure (extend i env) R (.var 0)
        (priorIndex (weaken w) (weaken x) (.var 0) (weaken p))
        (digitIndex (weaken w) (weaken x) (.var 0) (weaken p)) (weaken s)
      simp only [standard_value] at app
      rw [app,priorIndex_exact _ _ _ _ _ hp,digitIndex_exact _ _ _ _ _ hp]
      simpa [ew,ep,es,evalTerm,push,extend,one,succ,z,evalCode] using hh

theorem signedTable_standard (R:Code 4)(x s w t:Nat) :
  Holds standardStructure ![x,s,w,t] (signedTable R) ↔
  ∃ p≤(2^w.size)^(G2420.bits t),
    D2554.ChainCheck (2^w.size) (min (G2420.bits x) (G2420.bits t))
      p (fun i q r=>evalCode R ![i,q,r,s]=1) := by
  let e:Args 4:= ![x,s,w,t]
  have hc (p:Nat) :
      G2420.bits (evalTerm (indexClockT (.var 4) (len (.var 1))) (extend p e)) =
        min (G2420.bits x) (G2420.bits t) := by
    rw [←size_bits,indexClock_exact]
    change min (t.size) (x.size)=_
    rw [size_bits t,size_bits x,Nat.min_comm]
  have hq (p:Nat):
      evalTerm (quota (.var 3) (.var 4)) (extend p e)= (2^w.size)^(G2420.bits t) := by
    rw [quota_exact]
    rfl
  have ht (p:Nat) :
    Holds standardStructure (extend p e)
      (chainAt R (.var 3) (indexClockT (.var 4) (len (.var 1))) (.var 0) (.var 2)) ↔
      D2554.ChainCheck (2^w.size) (min (G2420.bits x) (G2420.bits t))
         p (fun i q r=>evalCode R ![i,q,r,s]=1) := by
    rw [chainAt_standard,hc]
    rfl
  change (∃ p:Nat, standardStructure.le p
    (value standardStructure (quota (.var 3) (.var 4)) (extend p e)) ∧
     Holds standardStructure (extend p e)
      (chainAt R (.var 3) (indexClockT (.var 4) (len (.var 1))) (.var 0) (.var 2))) ↔ _
  simp only [standard_value,hq,ht]
  rfl

#print axioms signedTable_standard
#print axioms chainAt_standard
end
end D2554.ChainFormula
