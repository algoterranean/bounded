import EmptyToken3410
import FirstRecord3229
namespace ATG.PAResearch.L3418
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3378 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410
open ATG.TwoSorted PaperI.NativeSATCode PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem rewindStartEmpty3418:rewindStart3410 A P A.zero=num M 11:=by
  unfold rewindStart3410 oldSealRow3410
  rw [(C).add0,(C).add0,←numSucc2973 A P 4,←numSucc2973 A P 5]
  simp only [scNum3370 A P]
theorem tokenRowEmpty3418:tokenRow3410 A P A.zero=num M 13:=by
  unfold tokenRow3410
  rw [rewindStartEmpty3418 A P,←show num M 1=A.succ A.zero from numSucc2973 A P 0,←numAdd2973 A P,←numSucc2973 A P 12]

include P in
theorem validFromPrefix3418(q b n T e W F:A.α)(h:PrefixGood3253 A P q b n T T e W F):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .decision):=by
  refine ⟨?_,(bodyExact3229 A P q b n T e W F).mpr ⟨h.lenF,h.markF,h.lenW,h.markW,h.init,h.shape,h.step⟩⟩

  exact (formula_local _ (staticFormula_scoped .decision)
      (n:=stepEnvI M q b n T A.zero A.zero) (n':=fun i=>if i=0 then q else b)
      (s:=stringsI M e W F) (s':=fun i=>if i=0 then e else W)
      (by intro j hj;interval_cases j<;>rfl) (by intro j hj;interval_cases j<;>rfl)).mpr h.static

-- Exact first native YES record at 15 physical rows for the actual
-- empty CNF; arbitrary PA model but fixed standard empty formula length.
include P in
theorem emptyFirstRecord3418(raw:List Bool)(q b:Nat)(hq:25<q)(W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) A.zero (num M 15) (num M 15) (embedWord2973 A raw) W F)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hStage3:StdStageUntouched3394 raw q b 3)(hStage4:StdStageUntouched3394 raw q b 4)
    (hStage6:StdStageUntouched3394 raw q b 6)(hCap:StdFirstCap3402 raw q b)
    (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)
    (hCand6:StdCandidateWidth3402 raw q b 6)(hCand:StdCapCandidate3410 raw q b)
    (hSeal:StdSeal3410 raw q b)(hRewind:StdInputRewind3410 raw q b)
    (hEcho:StdCandidateWidth3402 raw q b 18)(hEmpty:StdEmptyVerifier3410 raw q b):
    Eval M (stepEnvI M (num M q) (num M b) A.zero (num M 15) A.zero A.zero)
      (stringsI M (embedWord2973 A raw) W F) (firstRecord true):=by
  let q':=num M q;let b':=num M b;let T:=num M 15
  let e:=embedWord2973 A raw
  have hTime:ltP A (A.add (rewindStart3410 A P A.zero) (A.succ A.zero)) T:=by
    rw [rewindStartEmpty3418 A P,←show num M 1=A.succ A.zero from numSucc2973 A P 0,←numAdd2973 A P]
    exact numLt3362 A P 12 15 (by decide)
  have hSize:leP A (A.succ A.zero) T:=by
    rw [←show num M 1=A.succ A.zero from numSucc2973 A P 0]
    exact numMono2965 A P 1 15 (by decide)
  have hTok:=tokenEntry3410 A P raw q b (by omega) A.zero T W F hTrace hTime hSize hInit hEntry hMeasure hBack hStay hStage3 hStage4 hStage6 hCap hCand3 hCand4 hCand6 hCand hSeal hRewind hEcho
  rw [tokenRowEmpty3418 A P] at hTok
  have hi:ltP A (sc M (num M 13)) T:=by rw [scNum3370 A P];exact numLt3362 A P 14 15 (by decide)
  have ho:leP A (M).one T:=by rw [oneNum3370 A P];exact numMono2965 A P 1 15 (by decide)
  obtain ⟨h25,hYes⟩:=emptyTokenYes3410 A P raw q b hq T (num M 13) W F hTrace hi ho hTok hEmpty
  rw [scNum3370 A P] at h25
  rw [scNum3370 A P 13,scNum3370 A P 14] at hYes
  have hqb:leP A q' (sc M q'):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  have h25b:leP A (num M 25) (sc M q'):=le_trans A C _ _ _ (numMono2965 A P 25 q (by omega)) hqb
  have hNoEarlier(i st:A.α)(hi:ltP A i T)(hsB:leP A st (sc M q'))(ht:leP A q' st):
      ¬(M).bit (stateAtI M q' b' A.zero T i st) W:=by
    intro hb
    obtain ⟨k,hk,he⟩:=finiteIndex2973 A P i 15 (lt_le A _ _ hi)
    subst i
    have hklt:k<15:=Nat.lt_of_le_of_ne hk (fun he=>((strictPA3085 A P _ _).mpr hi).2 (congrArg (num M) he))
    have hK:k+(14-k)=14:=by omega
    have hEnd:leP A (num M (k+(14-k))) T:=by rw [hK];exact numMono2965 A P 14 15 (by decide)
    have hPersist:=terminalPersistsNum3410 A P q' b' A.zero T st e W F hTrace k (14-k) hEnd hsB ht hb
    rw [hK] at hPersist
    obtain ⟨p,_,hU⟩:=(hTrace.shape (num M 14) (numMono2965 A P 14 15 (by decide))).1
    have hEq:st=num M 25:=((hU st hsB).mp hPersist).trans ((hU (num M 25) h25b).mp h25.1).symm
    exact lt_not_le A C _ _ (numLt3362 A P 25 q hq) (hEq ▸ ht)
  apply (firstRecordExact3229 A P q' b' A.zero T e W F true).mpr
  exact ⟨validFromPrefix3418 A P _ _ _ _ _ _ _ hTrace,
    ⟨numLt3362 A P 0 15 (by decide),fun i hi=>⟨hNoEarlier i q' hi hqb (le_refl A C _),hNoEarlier i (sc M q') hi (le_refl A C _) hqb⟩⟩,hYes.1⟩
#print axioms rewindStartEmpty3418
#print axioms tokenRowEmpty3418
#print axioms validFromPrefix3418
#print axioms emptyFirstRecord3418
end ATG.PAResearch.L3418
