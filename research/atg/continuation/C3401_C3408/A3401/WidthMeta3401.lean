import StaticCert3401
namespace ATG.PAResearch.A3401
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
set_option maxHeartbeats 6000000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def maxStep(run mx:A.α):A.α:=if leP A (A.succ run) mx then mx else A.succ run
noncomputable def widthCell(mx p:A.α):A.α:=if p=A.zero then num M 2 else if leP A p mx then num M 1 else A.zero

include P in
theorem widthMaxGrow(run mx:A.α)(hr:leP A run mx):
    leP A (A.succ run) (maxStep A run mx)∧leP A mx (maxStep A run mx):=by
  unfold maxStep
  split
  · exact ⟨‹_›,le_refl A C _⟩
  · have hh:ltP A mx (A.succ run):=by by_contra hn;exact ‹¬leP A (A.succ run) mx› (not_lt_le A C _ _ hn)
    exact ⟨le_refl A C _,lt_le A _ _ hh⟩

include P in
theorem widthCellGrow(run mx p:A.α)(hr:leP A run mx):
    (if p=A.succ run then num M 1 else widthCell A P mx p)=widthCell A P (maxStep A run mx) p:=by
  classical
  by_cases hs:leP A (A.succ run) mx
  · rw [maxStep,if_pos hs]
    by_cases he:p=A.succ run
    · subst p;rw [if_pos rfl,widthCell,if_neg (by intro h;exact lt_irrefl A C A.zero (h ▸ succ_pos A C run)),if_pos hs]
    · rw [if_neg he]
  · rw [maxStep,if_neg hs]
    have hm:ltP A mx (A.succ run):=by by_contra hn;exact hs (not_lt_le A C _ _ hn)
    have hm':leP A mx run:=(lt_succ_le A C _ _).mp hm
    have he:mx=run:=le_antisymm A C _ _ hm' hr
    subst mx
    by_cases hp:p=A.succ run
    · subst p;rw [if_pos rfl,widthCell,if_neg (by intro h;exact lt_irrefl A C A.zero (h ▸ succ_pos A C run)),if_pos (le_refl A C _)]
    · rw [if_neg hp]
      unfold widthCell
      by_cases hz:p=A.zero
      · simp [hz]
      · rw [if_neg hz,if_neg hz]
        have hh:leP A p (A.succ run)↔leP A p run:=by
          constructor
          · intro ht
            rcases (le_lt_or_eq A C _ _).mp ht with h|h
            · exact (lt_succ_le A C _ _).mp h
            · exact False.elim (hp h)
          · intro ht
            exact le_trans A C _ _ _ ht (lt_le A _ _ (lt_self_succ A C _))
        rw [hh]

#print axioms widthMaxGrow
#print axioms widthCellGrow
end ATG.PAResearch.A3401
