import GlobalAdj3125
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "one" => oneA A

-- Actual bad-clause-start graph; [ep,L,start,F,N,x].
def failedClauseD3125:DFormula:=.ex (.ex
  (dand (clauseApp3109 (.var 2) (.var 1) (.var 4) (.var 3))
     (dand (.eq (.succ (.var 0)) (.var 1))
       (dand (windowApp3101 (nTerm3101 1) (.var 0) (.var 2) (.var 1) (.var 4) (.var 3))
         (.neg (prefixHitApp3101 (.var 0) (.var 5) (.var 2) (.var 1) (.var 4) (.var 3)))))))

def failedClauseRel3125(start F N x:A.α):Prop:=
  ∃L ep,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)∧
    A.succ ep=L∧RawWindowCode M (GlobalRawCode M F N) start L ep one∧
    ¬RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x)

include P in
theorem failedClauseExact3125(start F N x:A.α):
    feval E (Arithmetic.push start (Arithmetic.push F (Arithmetic.push N (fun _=>x)))) failedClauseD3125↔failedClauseRel3125 A P start F N x:=by
  unfold failedClauseD3125 failedClauseRel3125
  change (∃L ep,feval E (Arithmetic.push ep (Arithmetic.push L (Arithmetic.push start (Arithmetic.push F (Arithmetic.push N (fun _=>x)))))) (dand _ _))↔_
  apply exists_congr;intro L;apply exists_congr;intro ep
  rw [Arithmetic.dand_eval,clauseAppExact3109 A P,Arithmetic.dand_eval,Arithmetic.dand_eval,
    windowAppExact3101 A P,nTermEval3101 A P,show num M 1=one from zero_add A C _]
  simp only [Arithmetic.feval]
  rw [prefixHitAppExact3101 A P]
  constructor
  · rintro ⟨hc,he,hclose,hn⟩
    exact ⟨hc,he,hclose,fun h=>hn ((closeHit3125 A P _ L ep x hc he hclose).mpr h)⟩
  · rintro ⟨hc,he,hclose,hn⟩
    exact ⟨hc,he,hclose,fun h=>hn ((closeHit3125 A P _ L ep x hc he hclose).mp h)⟩

def prefixSkip3125:TS
  | 0=>.var 0
  | n+1=>.var (n+2)
def noEarlierD3125:DFormula:=
  .all (.imp (dlt (.var 0) (.var 1)) (.neg (substF prefixSkip3125 failedClauseD3125)))

include P in
theorem noEarlierExact3125(k F N x:A.α):
    feval E (Arithmetic.push k (Arithmetic.push F (Arithmetic.push N (fun _=>x)))) noEarlierD3125↔
      ∀j,ltP A j k→¬failedClauseRel3125 A P j F N x:=by
  unfold noEarlierD3125
  change (∀j,feval E (Arithmetic.push j (Arithmetic.push k (Arithmetic.push F (Arithmetic.push N (fun _=>x))))) (dlt _ _)→
    ¬feval E (Arithmetic.push j (Arithmetic.push k (Arithmetic.push F (Arithmetic.push N (fun _=>x))))) (substF prefixSkip3125 failedClauseD3125))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (Arithmetic.push j (Arithmetic.push k (Arithmetic.push F (Arithmetic.push N (fun _=>x))))) prefixSkip3125=
    Arithmetic.push j (Arithmetic.push F (Arithmetic.push N (fun _=>x))):=by
    funext i;cases i <;> rfl
  rw [hm,failedClauseExact3125 A P]
  rfl

include P in
theorem firstFailure3125(F N x:A.α)(h:∃start,failedClauseRel3125 A P start F N x):
    ∃start,failedClauseRel3125 A P start F N x∧
      ∀j,ltP A j start→¬failedClauseRel3125 A P j F N x:=by
  classical
  by_contra hn
  have hb:feval E (Arithmetic.push A.zero (Arithmetic.push F (Arithmetic.push N (fun _=>x)))) noEarlierD3125:=
    (noEarlierExact3125 A P _ _ _ _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
  have hs(k:A.α)(hk:feval E (Arithmetic.push k (Arithmetic.push F (Arithmetic.push N (fun _=>x)))) noEarlierD3125):
      feval E (Arithmetic.push (A.succ k) (Arithmetic.push F (Arithmetic.push N (fun _=>x)))) noEarlierD3125:=by
    apply (noEarlierExact3125 A P _ _ _ _).mpr
    intro j hj
    rcases (lt_succ_cases A C _ _).mp hj with hj'|he
    · exact (noEarlierExact3125 A P _ _ _ _).mp hk j hj'
    · subst j
      intro hf
      exact hn ⟨k,hf,(noEarlierExact3125 A P _ _ _ _).mp hk⟩
  obtain ⟨z,hz⟩:=h
  have hh:=expanded_induction A C noEarlierD3125 (Arithmetic.push F (Arithmetic.push N (fun _=>x))) hb hs (A.succ z)
  exact (noEarlierExact3125 A P _ _ _ _).mp hh z (lt_self_succ A C _) hz

#print axioms failedClauseExact3125
#print axioms noEarlierExact3125
#print axioms firstFailure3125
end ATG.PAResearch.L2781
