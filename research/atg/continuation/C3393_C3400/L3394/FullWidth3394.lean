import BackWidthPhase3394
import MeasureExists3386
import FullRestore3354
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3354
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

-- Entire forward measurement and backward width pass in same actual
-- constructed physical history. Exact state8 is consume_start, not NO.
include P in
theorem fullWidth3394(raw:List Bool)(q b:Nat)(hq:8<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (A.succ (A.add (num M 4) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b):
    let row:=A.succ (A.add (A.succ (A.add (num M 4) n)) n)
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T row (num M 8)) W∧
    (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
    (M).bit (headAtI M q' b' n T row J A.zero) W∧
    Measured3394 A P q' b' n T row n W:=by
  let start:=A.succ (A.add (num M 4) n)
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  have hFwd:ltP A (A.add (num M 4) n) T:=
    lt_le_trans A C _ _ _ (lt_self_succ A C _)
      (le_trans A C _ _ _ (add_ge_left A start n) (lt_le A _ _ hTime))
  obtain ⟨hs,hi,hh,hslots,hleft,hright⟩:=measuredFromBlank3386 A P raw q b (by omega) n T W F hTrace hFwd hSize hInit hEntry hMeasure
  have hBase:BackWidthCore3394 A P A.zero n q' b' n T start W:=by
    refine ⟨n,zero_add A C _,?_⟩
    rw [(C).add0]
    exact ⟨hs,hi,hh,hslots,hleft,hright⟩
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  exact backExit3394 A P n q' b' n T start e W F (num M 8) hTrace
    (embeddedLenBack3386 A P raw W q b (by omega) hRank hBack)
    (embeddedInputStay3394 A P raw q b hStay)
    (numLt3362 A P 6 q (by omega)) hTime hSize hBase

include P in
theorem fullWidthExists3394(raw rank:List Bool)(q b:Nat)(hq:8<q)(n T F:A.α)
    (hStatic:Eval listModel (fixedNums3362 q b) (fixedWords3362 raw rank) (staticFormula .decision))
    (hF:(M).length F=A.succ n)
    (hTime:ltP A (A.add (A.succ (A.add (num M 4) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 (raw++[true]) q b)(hEntry:StdEntry3378 (raw++[true]) q b)
    (hMeasure:StdMeasure3378 (raw++[true]) q b)
    (hBack:StdLenBack3386 (raw++[true]) q b)(hStay:StdLenBackInput3394 (raw++[true]) q b):
    let row:=A.succ (A.add (A.succ (A.add (num M 4) n)) n)
    let q':=num M q
    let b':=num M b
    ∃W,PrefixGood3253 A P q' b' n T T (embedWord2973 A (raw++[true])) W F∧
    (M).bit (stateAtI M q' b' n T row (num M 8)) W∧
    (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
    (M).bit (headAtI M q' b' n T row J A.zero) W∧
    Measured3394 A P q' b' n T row n W:=by
  obtain ⟨W,hTrace⟩:=fixedTrace3362 A P raw rank q b n T F hStatic hF
  exact ⟨W,hTrace,fullWidth3394 A P _ q b hq n T W F hTrace hTime hSize hInit hEntry hMeasure hBack hStay⟩

include P in
theorem fullWidthTime3394(n:A.α):
    A.succ (A.add (A.succ (A.add (num M 4) n)) n)=A.add (num M 4) (A.mul (twoA A) (A.succ n)):=
  restoreTime3354 A P (num M 4) n

#print axioms fullWidth3394
#print axioms fullWidthExists3394
#print axioms fullWidthTime3394
end ATG.PAResearch.L3394
