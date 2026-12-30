import FirstFailure3125
import ParserTimeBound3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "τ" => parserTime3093 A P

-- Actual arithmetic prefix "all earlier token-start times ≤ row".
-- [j,k,row,u,v], then witness for the β timestamp graph.
def noLaterD3133:DFormula:=
  .all (.imp (dlt (.var 0) (.var 1))
    (.neg (.ex (dand (chronoApp3101 (.var 0) (.var 1) (.var 4) (.var 5))
      (dlt (.var 3) (.var 0))))))

include P in
theorem noLaterExact3133(k row u v:A.α):
    feval E (Arithmetic.push k (Arithmetic.push row (Arithmetic.push u (fun _=>v)))) noLaterD3133↔
      ∀j,ltP A j k→leP A (τ u v j) row:=by
  unfold noLaterD3133
  change (∀j,feval E _ (dlt _ _)→¬(∃r,feval E (Arithmetic.push r (Arithmetic.push j (Arithmetic.push k (Arithmetic.push row (Arithmetic.push u (fun _=>v)))))) (dand _ _)))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H]
  apply imp_congr Iff.rfl
  simp only [Arithmetic.dand_eval,chronoAppExact3101 A P,Arithmetic.dlt_eval E H]
  change (¬∃r,r=τ u v j∧ltP A row r)↔leP A (τ u v j) row
  constructor
  · intro h;exact not_lt_le A C _ _ (fun hh=>h ⟨_,rfl,hh⟩)
  · rintro h ⟨r,rfl,hr⟩;exact lt_not_le A C _ _ hr h

-- Every internal physical parser row before EOF has a unique raw
-- token bracket. No external finite iteration over nonstandard N.
include P in
theorem timeBracket3133(F N u v row:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hr:ltP A row (τ u v N)):
    ∃t,ltP A t N∧leP A (τ u v t) row∧ltP A row (τ u v (A.succ t)):=by
  classical
  have hz:τ u v A.zero=A.zero:=by unfold parserTime3093;rw [hc.1,(C).mul0,(C).add0]
  by_contra hn
  have hb:feval E (Arithmetic.push A.zero (Arithmetic.push row (Arithmetic.push u (fun _=>v)))) noLaterD3133:=
    (noLaterExact3133 A P _ _ _ _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
  -- Guard bounded by N so only actual source timestamps are used.
  have hs(k:A.α)(hk:feval E (Arithmetic.push k (Arithmetic.push row (Arithmetic.push u (fun _=>v)))) noLaterD3133):
      feval E (Arithmetic.push (A.succ k) (Arithmetic.push row (Arithmetic.push u (fun _=>v)))) noLaterD3133:=by
    apply (noLaterExact3133 A P _ _ _ _).mpr
    intro j hj
    rcases (lt_succ_cases A C _ _).mp hj with hj'|he
    · exact (noLaterExact3133 A P _ _ _ _).mp hk j hj'
    · subst j
      by_cases hlt:ltP A N k
      · exact False.elim (lt_not_le A C _ _ hr ((noLaterExact3133 A P _ _ _ _).mp hk N hlt))
      · have hkN:leP A k N:=not_lt_le A C _ _ hlt
        rcases zero_or_succ A C k with he|⟨t,he⟩
        · rw [he,hz];exact zero_le A C _
        · have htN:ltP A t N:=(succ_le_lt A C _ _).mp (he ▸ hkN)
          have ht:ltP A t k:=he ▸ lt_self_succ A C _
          have hrow:= (noLaterExact3133 A P _ _ _ _).mp hk t ht
          exact not_lt_le A C _ _ (fun hh=>hn ⟨t,htN,hrow,he ▸ hh⟩)
  have h:=expanded_induction A C noLaterD3133 (Arithmetic.push row (Arithmetic.push u (fun _=>v))) hb hs (A.succ N)
  exact lt_not_le A C _ _ hr ((noLaterExact3133 A P _ _ _ _).mp h N (lt_self_succ A C _))

include P in
theorem timeBracketUnique3133(F N u v row t t':A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hn:ltP A t N)(hn':ltP A t' N)
    (hlo:leP A (τ u v t) row)(hhi:ltP A row (τ u v (A.succ t)))
    (hlo':leP A (τ u v t') row)(hhi':ltP A row (τ u v (A.succ t'))):t=t':=by
  rcases trichotomy A C t t' with h|h|h
  · have hm:=parserTimeMono3109 A P F N u v _ _ hc ((succ_le_lt A C _ _).mpr h) (lt_le A _ _ hn')
    exact False.elim (lt_not_le A C _ _ hhi (le_trans A C _ _ _ hm hlo'))
  · exact h
  · have hm:=parserTimeMono3109 A P F N u v _ _ hc ((succ_le_lt A C _ _).mpr h) (lt_le A _ _ hn)
    exact False.elim (lt_not_le A C _ _ hhi' (le_trans A C _ _ _ hm hlo))

#print axioms noLaterExact3133
#print axioms timeBracket3133
#print axioms timeBracketUnique3133
end ATG.PAResearch.L2781
