import WRepRepresented2458
import AdviceOldBridge
import MarkedList

/-! Actual paid unary generation for small numeric advice. Output size
is paid by an exterior polynomial clock in the genuine unary seed.
No exponential function on an arbitrarily short unbounded number is
asserted to be formed. -/
namespace ATG.PaperII.PaidUnary2458
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare ATG.BinaryPVSelect
open ATG.C2438 G2436 G2444 ATG.C2430 ATG.PaperII.FormedConcat2445
open PaperI.Native Filter
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def presenceCode : Code 3 := .compose (leT (succ (.var 0)) (.var 2))
def onesCode : Code 3 := .compose one

def unaryClock (d : Nat) : Term 2 :=
  powerClock (addClock (.var 0) (cClock 2)) d

def paidUnaryTerm (d : Nat) : Term 2 :=
  markedTerm presenceCode onesCode (unaryClock d)

theorem unaryClock_exact (d m k : Nat) :
    (evalTerm (unaryClock d) ![seed m,k]).size=(m+2)^d := by
  unfold unaryClock
  rw [powerClock_size,addClock_exact,cClock_exact]
  change ((seed m).size+2)^d=_
  rw [seed_size_exact]

theorem presence_exact (m k j : Nat) :
    evalCode presenceCode (push j ![seed m,k]) = (if j<k then 1 else 0) := by
  change evalCode leCode (fun i=>evalTerm ((![succ (.var 0),.var 2]:Fin 2→Term 3) i)
    (push j ![seed m,k]))=_
  rw [eval_vec2,le_exact]
  rfl

theorem paidUnaryTerm_exact (d m k : Nat) (hk:k≤(m+2)^d) :
    evalTerm (paidUnaryTerm d) ![seed m,k] = markNum (List.replicate k true) := by
  rw [←G2444.mark_eq]
  apply marked_word_output
  · rw [←G2428.size_bits,unaryClock_exact]
    simpa using hk
  · intro j hj
    rw [List.length_replicate] at hj
    rw [presence_exact,if_pos hj]
    decide
  · intro j hj _
    rw [List.length_replicate] at hj
    rw [presence_exact,if_neg (by omega)]
  · intro j hj
    rw [List.length_replicate] at hj
    change 1≠0↔(List.replicate k true)[j]?.getD false=true
    simp [hj]

theorem marked_small_unary_rep (U : Ultrafilter Nat) (t : Seq) (ht : Small U t) :
    represented U (fun m=>markNum (List.replicate (t m) true)) := by
  obtain ⟨d,hd⟩:=ht
  let arg : Fin 2→Seq := ![seed,t]
  have harg : ∀ j,represented U (arg j) := by
    intro j
    fin_cases j
    · exact core_represented U CoreRep.seed
    · exact small_rep U (show Small U t from ⟨d,hd⟩)
  have h := (fullHull U).term_rep (paidUnaryTerm d) arg harg
  apply represented_equiv U h
  apply hd.mono
  intro m hm
  have he : (fun j=>arg j m)=![seed m,t m] := by funext j; fin_cases j <;> rfl
  rw [he]
  exact (paidUnaryTerm_exact d m (t m) hm).symm

#print axioms unaryClock_exact
#print axioms paidUnaryTerm_exact
#print axioms marked_small_unary_rep
end
end ATG.PaperII.PaidUnary2458
