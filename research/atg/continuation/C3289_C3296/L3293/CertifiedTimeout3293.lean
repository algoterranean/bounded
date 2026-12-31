import Persistent3293
namespace ATG.PAResearch.L3293
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3285
open Arithmetic (feval push)
set_option maxHeartbeats 4000000
attribute [local irreducible] pinnedRun3285 wrongYesD3285 wrongNoD3285 timeoutD3285
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
-- Free code e. [F,d,e] for soundness and timeout; [d,F,e] for totality.
def certMap3293(total:Bool):TS
  | 0=>.var 2
  | 1=>if total then .var 0 else .var 1
  | _=>if total then .var 1 else .var 0
def certSound3293:DFormula:=
  .all (.all (.imp (.neg (.eq (.var 0) .zero))
    (.neg (substF (certMap3293 false) (dor wrongYesD3285 wrongNoD3285)))))
def certTotal3293:DFormula:=
  .all (.imp (.neg (.eq (.var 0) .zero)) (.ex
    (substF (certMap3293 true) (dor (pinnedRun3285 true) (pinnedRun3285 false)))))
def certBoth3293:DFormula:=dand certSound3293 certTotal3293
def certTimeout3293:DFormula:=
  .all (.imp (dle (.succ .zero) (.var 0)) (.ex
    (dand (.neg (.eq (.var 0) .zero)) (substF (certMap3293 false) timeoutD3285))))

include P in
theorem certMapExact3293(ρ:A.Env)(d F:A.α)(v:Bool):
    Arithmetic.envT E (if v then push d (push F ρ) else push F (push d ρ)) (certMap3293 v)=
    correctEnv3285 A (ρ 0) d F:=by
  funext j;rcases j with _|_|j<;>cases v<;>rfl

include P in
theorem certSoundExact3293(ρ:A.Env):feval A ρ certSound3293↔Sound3293 A P (ρ 0):=by
  rw [←feval_expanded A C]
  unfold certSound3293 Sound3293
  change (∀d F,F≠A.zero→¬feval E (push F (push d ρ)) (substF (certMap3293 false) (dor wrongYesD3285 wrongNoD3285)))↔_
  have h(d F:A.α):feval E (push F (push d ρ)) (substF (certMap3293 false) (dor wrongYesD3285 wrongNoD3285))↔Wrong3293 A P (ρ 0) d F:=by
    rw [Arithmetic.substF_eval,show Arithmetic.envT E (push F (push d ρ)) (certMap3293 false)=correctEnv3285 A (ρ 0) d F from certMapExact3293 A P ρ d F false,
      feval_expanded A C,Arithmetic.dor_eval]
    unfold wrongYesD3285 wrongNoD3285 Wrong3293
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,pinnedRunExact3285 A P,pinnedRunExact3285 A P,pinnedSatExact3285 A P,pinnedSatExact3285 A P]
    rfl
  exact forall_congr' (fun d=>forall_congr' (fun F=>imp_congr Iff.rfl (not_congr (h d F))))

include P in
theorem certTotalExact3293(ρ:A.Env):feval A ρ certTotal3293↔Total3293 A P (ρ 0):=by
  rw [←feval_expanded A C]
  unfold certTotal3293 Total3293
  change (∀F,F≠A.zero→∃d,feval E (push d (push F ρ)) (substF (certMap3293 true) (dor (pinnedRun3285 true) (pinnedRun3285 false))))↔_
  have h(F d:A.α):feval E (push d (push F ρ)) (substF (certMap3293 true) (dor (pinnedRun3285 true) (pinnedRun3285 false)))↔
    (NumericTerminal A P true (ρ 0) F d∨NumericTerminal A P false (ρ 0) F d):=by
    rw [Arithmetic.substF_eval,show Arithmetic.envT E (push d (push F ρ)) (certMap3293 true)=correctEnv3285 A (ρ 0) d F from certMapExact3293 A P ρ d F true,
      feval_expanded A C,Arithmetic.dor_eval,pinnedRunExact3285 A P,pinnedRunExact3285 A P]
  exact forall_congr' (fun F=>imp_congr Iff.rfl (exists_congr (h F)))

include P in
theorem certBothExact3293(ρ:A.Env):feval A ρ certBoth3293↔Sound3293 A P (ρ 0)∧Total3293 A P (ρ 0):=by
  unfold certBoth3293
  rw [Arithmetic.dand_eval,certSoundExact3293 A P,certTotalExact3293 A P]

include P in
theorem certTimeoutExact3293(ρ:A.Env)(hv:NumericValid A P (ρ 0)):
    feval A ρ certTimeout3293↔TimeoutUnbounded3293 A P (ρ 0):=by
  rw [←feval_expanded A C]
  unfold certTimeout3293 TimeoutUnbounded3293
  change (∀d,feval E (push d ρ) (dle (.succ .zero) (.var 0))→∃F,feval E (push F (push d ρ)) (dand _ _))↔_
  apply forall_congr';intro d
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply exists_congr;intro F
  rw [Arithmetic.dand_eval]
  change (F≠A.zero∧feval E (push F (push d ρ)) (substF (certMap3293 false) timeoutD3285))↔_
  constructor
  · rintro ⟨hf,ht⟩
    rw [Arithmetic.substF_eval,show Arithmetic.envT E (push F (push d ρ)) (certMap3293 false)=correctEnv3285 A (ρ 0) d F from certMapExact3293 A P ρ d F false,
      feval_expanded A C,timeoutDExact3285 A P,←physicalTimeoutExact3277 A P (ρ 0) F d hv hf] at ht
    exact ⟨hf,ht⟩
  · rintro ⟨hf,ht⟩
    refine ⟨hf,?_⟩
    rw [Arithmetic.substF_eval,show Arithmetic.envT E (push F (push d ρ)) (certMap3293 false)=correctEnv3285 A (ρ 0) d F from certMapExact3293 A P ρ d F false,
      feval_expanded A C,timeoutDExact3285 A P,←physicalTimeoutExact3277 A P (ρ 0) F d hv hf]
    exact ht

include P in
theorem certTimeoutConsequence3293(ρ:A.Env)(hn:¬feval A ρ PA_TDec)(hc:feval A ρ certBoth3293):
    feval A ρ certTimeout3293:=by
  obtain ⟨hs,ht⟩:=(certBothExact3293 A P ρ).mp hc
  have h1:oneA A≠A.zero:=(C).noZero _
  obtain ⟨d,hd|hd⟩:=ht (oneA A) h1
  all_goals
    have hv:=numeric_terminal_implies_valid A P _ _ _ _ hd
    exact (certTimeoutExact3293 A P ρ hv).mpr ((negativeTimeoutCharacter3293 A P ρ).mp hn _ hv hs ht)

#print axioms certMapExact3293
#print axioms certSoundExact3293
#print axioms certTotalExact3293
#print axioms certBothExact3293
#print axioms certTimeoutExact3293
#print axioms certTimeoutConsequence3293
end ATG.PAResearch.L3293
