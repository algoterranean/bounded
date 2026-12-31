import FamilyClock3313
import NormSlots3313
import TerminalUnique3269
namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3285 ATG.PAResearch.L3293
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxHeartbeats 4000000
attribute [local irreducible] timeoutD3285 normContrMatrix3313
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Free e; [F,N,d,e] after the three quantifiers.
def timeoutGenMap3313:TS
  | 0=>.var 0 | 1=>.var 1 | _=>.zero
def timeoutRunMap3313:TS
  | 0=>.var 3 | 1=>.var 2 | _=>.var 0
def familyTimeoutD3313(G:DFormula):DFormula:=
  .all (.imp (dle (.succ .zero) (.var 0)) (.ex (.ex
    (dand (substF timeoutGenMap3313 G) (substF timeoutRunMap3313 timeoutD3285)))))
include P in
theorem familyTimeoutExact3313(G:DFormula)(e:A.α)(hv:NumericValid A P e)
    (hn:∀N F,feval A (familyEnv3313 A F N) G→F≠A.zero):
    feval A (fun _=>e) (familyTimeoutD3313 G)↔
    ∀d,leP A (oneA A) d→∃N F,feval A (familyEnv3313 A F N) G∧PhysicalTimeout3277 A P e F d:=by
  unfold familyTimeoutD3313
  change (∀d,feval A (Arithmetic.push d (fun _=>e)) (dle (.succ .zero) (.var 0))→
     ∃N F,feval A (Arithmetic.push F (Arithmetic.push N (Arithmetic.push d (fun _=>e)))) (dand _ _))↔_
  have hg(d N F:A.α):Arithmetic.envT A (Arithmetic.push F (Arithmetic.push N (Arithmetic.push d (fun _=>e)))) timeoutGenMap3313=familyEnv3313 A F N:=by
    funext i;rcases i with _|_|i<;>rfl
  have hr(d N F:A.α):Arithmetic.envT A (Arithmetic.push F (Arithmetic.push N (Arithmetic.push d (fun _=>e)))) timeoutRunMap3313=correctEnv3285 A e d F:=by
    funext i;rcases i with _|_|i<;>rfl
  apply forall_congr';intro d
  have hd:feval A (Arithmetic.push d (fun _=>e)) (dle (.succ .zero) (.var 0)) ↔leP A (oneA A) d:=by
    rw [←feval_expanded A C,Arithmetic.dle_eval _ (expanded_base A C)]
    rfl
  rw [hd]
  apply imp_congr Iff.rfl
  apply exists_congr;intro N
  apply exists_congr;intro F
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,hg,hr,timeoutDExact3285 A P]
  constructor
  · rintro ⟨hG,hT⟩
    exact ⟨hG,(physicalTimeoutExact3277 A P e F d hv (hn N F hG)).mpr hT⟩
  · rintro ⟨hG,hT⟩
    exact ⟨hG,(physicalTimeoutExact3277 A P e F d hv (hn N F hG)).mp hT⟩

-- A single actual first terminal beyond the ordinary clock suffices
-- for actual all-live timeout, even for arbitrary represented code.
include P in
theorem lateRecordTimeout3313(e F d q b n t Z T:A.α)(s:Bool)
    (hv:NumericValid A P e)(hn:F≠A.zero)
    (hr:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord s))
    (hp:PowGraph A P (A.add n (twoA A)) d T)(hLate:ltP A T t):
    PhysicalTimeout3277 A P e F d:=by
  apply (physicalTimeoutExact3277 A P e F d hv hn).mpr
  suffices h:∀v,¬NumericTerminal A P v e F d from ⟨h false,h true⟩
  intro v ht
  obtain ⟨q',b',n',t',W,T',hr',hp',hle⟩:=powerFirst3277 A P v e F d ht
  have hZ:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F s).mp hr).1
  have hW:=prefixFromTrace3269 A P q' b' n' t' e W F ((firstRecordExact3229 A P q' b' n' t' e W F v).mp hr').1
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e Z W hZ.static hW.static
  have hnn:n=n':=(C).inj _ _ (hZ.lenF.symm.trans hW.lenF)
  subst q';subst b';subst n'
  obtain ⟨x,hx,hu⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
  have he:T'=T:=(hu T' hp').trans (hu T hp).symm
  subst T'
  have hlt:ltP A t' t:=le_lt_trans A C _ _ _ hle hLate
  have heq: t'=t:=(orderedTerminal3269 A P q b n t t' e Z W F s v (lt_le A _ _ hlt) hr hr').1
  exact ((strictPA3085 A P _ _).mpr hlt).2 heq

#print axioms familyTimeoutExact3313
#print axioms lateRecordTimeout3313
end ATG.PAResearch.L3313
