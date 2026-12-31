import PowerAbsorb3321
import RawCap3321
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

-- Same internal stage admits the literal numeric code and all prefix
-- runs whose input base is within the actual cubic (or fixed a) bound.
include P in
theorem stageContainsTerminal3321(n e a d F m:A.α)(v:Bool)
    (hlen:(M).length F=A.succ m)
    (hsize:leP A (A.add m (twoA A)) (pw (A.add n (twoA A)) a))
    (ht:NumericTerminal A P v e F d):
    let s:=pw (A.add n (twoA A)) (stageDegree3321 A e a d)
    ltP A e s∧RawTerminal3321 A P v e F s:=by
  obtain ⟨he,_,hbound⟩:=stageAbsorb3321 A P n e a d
  obtain ⟨q,b,m',t,W,T,hr,hp,hT⟩:=powerFirst3277 A P v e F d ht
  have hW:=prefixFromTrace3269 A P q b m' t e W F ((firstRecordExact3229 A P q b m' t e W F v).mp hr).1
  have h:m'=m:=(C).inj _ _ (hW.lenF.symm.trans hlen)
  subst m'
  have hpow:T=pw (A.add m (twoA A)) d:=(powRun_graph A P _ _ _).mp hp
  subst T
  exact ⟨he,⟨q,b,m,t,W,le_trans A C _ _ _ hT (hbound _ hsize),hr⟩⟩

-- Absorb a physically paid *whole stage prefix* polynomial overhead:
-- if elapsed is at most (n+s+2)^c, it fits the common raised degree.
theorem stageOverhead3321(n h c:A.α)(hh:leP A (oneA A) h):
    let B:=A.add n (twoA A)
    let s:=pw B h
    leP A (pw (A.add s B) c) (pw B (A.mul (A.succ h) c)):=by
  dsimp only
  let B:=A.add n (twoA A)
  let s:=pw B h
  have hb:leP A (twoA A) B:=add_ge_right A C _ _
  have hb1:leP A (oneA A) B:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hb
  have hBs:leP A B s:=by
    have hh':=powerExpMono3321 A P B (oneA A) h hb1 hh
    rw [power_one] at hh'
    exact hh'
  have h1:leP A (A.add s B) (A.add s s):=add_mono_left A C _ _ s hBs
  have h2:=mul_mono_left A C _ _ s hb
  rw [mul_comm A C s (twoA A),two_mul A C,mul_comm A C s B] at h2
  have h3:leP A (A.add s B) (pw B (A.succ h)):=by
    rw [power_succ]
    exact le_trans A C _ _ _ h1 h2
  have hh':=powerBaseMono3321 A P (A.add s B) (pw B (A.succ h)) c h3
  rw [←powerCompose3321 A P (A.succ h) c B] at hh'
  exact hh'
#print axioms stageContainsTerminal3321
#print axioms stageOverhead3321
end ATG.PAResearch.L3321
