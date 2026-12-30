import FirstFailure3125
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def RawSat3165(F N x:A.α):Prop:=
  ∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
    RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x)

-- free [k,p,F,N]; inside universal bad-clause-start binder
def satIndexMap3165:TS
  | 0=>.var 0
  | 1=>.var 3
  | 2=>.var 4
  | _=>.add (.var 2) (.var 1)
def satIndexD3165:DFormula:=.all (.neg (substF satIndexMap3165 failedClauseD3125))
def satEnv3165(k p F N:A.α):A.Env:=Arithmetic.push k (Arithmetic.push p (Arithmetic.push F (fun _=>N)))
include P in
theorem satIndexExact3165(k p F N:A.α):
    feval E (satEnv3165 A k p F N) satIndexD3165↔RawSat3165 A P F N (A.add p k):=by
  unfold satIndexD3165 RawSat3165
  change (∀start,¬feval E (Arithmetic.push start (satEnv3165 A k p F N)) (substF _ _))↔_
  have hm(start:A.α):Arithmetic.envT E (Arithmetic.push start (satEnv3165 A k p F N)) satIndexMap3165=
      Arithmetic.push start (Arithmetic.push F (Arithmetic.push N (fun _=>A.add p k))):=by
    funext i;rcases i with _|_|_|i<;>rfl
  have eq(start:A.α):feval E (Arithmetic.push start (satEnv3165 A k p F N)) (substF satIndexMap3165 failedClauseD3125)↔
      failedClauseRel3125 A P start F N (A.add p k):=by
    rw [Arithmetic.substF_eval,hm]
    exact failedClauseExact3125 A P start F N (A.add p k)
  simp only [eq]
  constructor
  · intro h start L hc
    by_contra hf
    obtain ⟨ep,he,_,hclose,_⟩:=hc.2
    have hep:A.succ ep=L:=by rw [←scEq3005 A P];exact he
    exact h start ⟨L,ep,hc,hep,hclose,hf⟩
  · intro h start hf
    obtain ⟨L,ep,hc,_,_,hf⟩:=hf
    exact hf (h start L hc)
def noSatEarlier3165:DFormula:=.all (.imp (dlt (.var 0) (.var 1)) (.neg (substF prefixSkip3125 satIndexD3165)))
include P in
theorem noSatEarlierExact3165(k p F N:A.α):
    feval E (satEnv3165 A k p F N) noSatEarlier3165↔
      ∀j,ltP A j k→¬RawSat3165 A P F N (A.add p j):=by
  unfold noSatEarlier3165
  change (∀j,feval E (Arithmetic.push j (satEnv3165 A k p F N)) (dlt _ _)→
    ¬feval E (Arithmetic.push j (satEnv3165 A k p F N)) (substF _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (Arithmetic.push j (satEnv3165 A k p F N)) prefixSkip3125=satEnv3165 A j p F N:=by
    funext i;cases i<;>rfl
  rw [hm,satIndexExact3165 A P]
  rfl
include P in
theorem leastSat3165(p F N z:A.α)(hz:RawSat3165 A P F N (A.add p z)):
    ∃k,leP A k z∧RawSat3165 A P F N (A.add p k)∧∀j,ltP A j k→¬RawSat3165 A P F N (A.add p j):=by
  classical
  have h:∃k,RawSat3165 A P F N (A.add p k)∧∀j,ltP A j k→¬RawSat3165 A P F N (A.add p j):=by
    by_contra hn
    have hb:feval E (satEnv3165 A A.zero p F N) noSatEarlier3165:=
      (noSatEarlierExact3165 A P _ _ _ _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
    have hs(k:A.α)(hk:feval E (satEnv3165 A k p F N) noSatEarlier3165):
        feval E (satEnv3165 A (A.succ k) p F N) noSatEarlier3165:=by
      apply (noSatEarlierExact3165 A P _ _ _ _).mpr
      intro j hj
      rcases (lt_succ_cases A C _ _).mp hj with hj'|he
      · exact (noSatEarlierExact3165 A P _ _ _ _).mp hk j hj'
      · subst j
        intro hf
        exact hn ⟨k,hf,(noSatEarlierExact3165 A P _ _ _ _).mp hk⟩
    have hh:=expanded_induction A C noSatEarlier3165 (Arithmetic.push p (Arithmetic.push F (fun _=>N))) hb hs (A.succ z)
    exact (noSatEarlierExact3165 A P _ _ _ _).mp hh z (lt_self_succ A C _) hz
  obtain ⟨k,hk,hno⟩:=h
  exact ⟨k,not_lt_le A C _ _ (fun h=>hno z h hz),hk,hno⟩
#print axioms satIndexExact3165
#print axioms noSatEarlierExact3165
#print axioms leastSat3165
end ATG.PAResearch.L2781
