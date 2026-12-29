import OrdinaryCompiler2438
import PNP.Complexity.ClassP
namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVProof
open PNP.TM PNP.Strings PNP.Complexity
set_option maxHeartbeats 1000000

def markedTime {n:Nat}(p:Polynomial)(a:Term n):Term n:=polyClock p (wordClock a)
def markedCap {n:Nat}(p:Polynomial)(a:Term n):Term n:=
  mulClock (cClock 2) (addClock (wordClock a) (markedTime p a))
def markedInit {n k:Nat}(tm:TM k)(p:Polynomial)(a:Term n):Term n :=
  packT (markedCap p a) (fun i=>substTerm (fun _=>a) (initTerms tm i))
def markedFinal {n k:Nat}(tm:TM k)(p:Polynomial)(a:Term n):Term n :=
  substTerm (![markedTime p a,markedCap p a,markedInit tm p a]) (finalState tm)

theorem markedFinal_exact {n k:Nat}(tm:TM k)(p:Polynomial)(a:Term n)(x:Args n)(raw:BitString)
    (ha:evalTerm a x=markNum raw):
    evalTerm (markedFinal tm p a) x=
      stateNum (steps tm (initConfig tm raw) (Polynomial.eval p raw.length)).state := by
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
  have hcap: 2*(max (initConfig tm raw).tape.left.length (initConfig tm raw).tape.right.length+t.size)≤c.size:=by
    rw [hc]
    cases raw <;> simp [initConfig,initTape] <;> omega
  rw [markedFinal,eval_subst]
  have he:evalSub (![markedTime p a, markedCap p a, markedInit tm p a]) x=
      push t ![c,pack c (enc (initConfig tm raw))] := by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>have h:i=0:=Fin.eq_zero i;subst i; exact hp
  rw [he,finalState_exact tm (initConfig tm raw) c t hcap,ht]

def decisionCode {n k:Nat}(tm:TM k)(p:Polynomial)(a:Term n):Code n :=
  .compose (eqT (markedFinal tm p a) (num k))

theorem decisionCode_exact {n k:Nat}(tm:TM k)(p:Polynomial)(hp:timeComplexity tm p.eval)
    (a:Term n)(x:Args n)(raw:BitString)(ha:evalTerm a x=markNum raw):
    evalCode (decisionCode tm p a) x≤1 ∧
    (evalCode (decisionCode tm p a) x=1 ↔ accepts tm raw) := by
  change evalTerm (eqT (markedFinal tm p a) (num k)) x≤1 ∧
    (evalTerm (eqT (markedFinal tm p a) (num k)) x=1 ↔ _)
  rw [eqT_value,markedFinal_exact tm p a x raw ha,num_exact]
  by_cases h:stateNum (steps tm (initConfig tm raw) (p.eval raw.length)).state=k
  · have hacc:accepts tm raw:=(accepts_final tm raw _ (hp raw)).2 ((stateNum_accept _).mp h)
    simp [h,hacc]
  · have hacc:¬accepts tm raw:=fun hh=>h ((stateNum_accept _).mpr ((accepts_final tm raw _ (hp raw)).mp hh))
    simp [h,hacc]

/-- Ordinary deterministic P on a self-delimiting tuple language gives
    a genuine Boolean-valued formed code. No arbitrary operation oracle. -/
theorem tuple_P_formed {n:Nat}(P:Args n→Prop)(H:inP (tupleLang P)):
    ∃ c:Code n,∀ x:Args n, evalCode c x≤1 ∧ (evalCode c x=1 ↔ P x) := by
  obtain ⟨k,tm,hdec,⟨p,hp⟩⟩:=H
  refine ⟨decisionCode tm p (tupleMark n),?_⟩
  intro x
  obtain ⟨hb,ha⟩:=decisionCode_exact tm p hp (tupleMark n) x (rawTuple x) (tupleMark_exact x)
  refine ⟨hb,ha.trans ?_⟩
  rw [raw_tuple_same]
  exact (hdec (tupleEncode x)).2.trans (tupleLang_exact P x)

#print axioms markedFinal_exact
#print axioms decisionCode_exact
#print axioms tuple_P_formed
end ATG.C2438
