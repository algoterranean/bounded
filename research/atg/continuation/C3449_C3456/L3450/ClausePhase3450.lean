import ClauseSyntax3450
import SignStart3442
import FlagFold3442
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

-- Exterior code families for every sign and incoming hit/cap flags.
-- Each endpoint is the literal original inside state selected by
-- actual updated flags; no proposed semantic solver is assumed.
def ClauseMachine3450(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat):Prop:=
  ∀hit cap pos:Bool,∃sign1 sign2 first f1 f2 stroke s1 s2:Nat,
    ∃capS:Bool→Nat,∃rew:Bool→Bool→Nat,
    let sg:=if pos then 1 else 0
    StdSignPrelude3442 raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke sg∧
    LiteralEndCert3434 raw q b stroke s1 s2 sg hit cap capS rew inside∧
    StdStrokeRepeat3434 raw q b stroke s1 s2

structure ClausePlan3450(A:Arithmetic.{0}) where
  count:A.α
  rowA:A.α
  rowB:A.α
  ipA:A.α
  ipB:A.α
  varA:A.α
  varB:A.α
  signs:A.α
  hitFlags:A.α
  capFlags:A.α

noncomputable def row3450(plan:ClausePlan3450 A)(k:A.α):A.α:=beta E plan.rowA plan.rowB k
noncomputable def ip3450(plan:ClausePlan3450 A)(k:A.α):A.α:=beta E plan.ipA plan.ipB k
noncomputable def var3450(plan:ClausePlan3450 A)(k:A.α):A.α:=beta E plan.varA plan.varB k
noncomputable def pos3450(plan:ClausePlan3450 A)(k:A.α):Bool:=by
  classical
  exact if (M).bit k plan.signs then true else false
def litTruth3450(plan:ClausePlan3450 A)(w k:A.α):Prop:=
  if pos3450 A P plan k then (M).bit (var3450 A P plan k) w else ¬(M).bit (var3450 A P plan k) w
noncomputable def extraRow3450(plan:ClausePlan3450 A)(k:A.α):A.α:=
  next3_3442 A P (next3_3442 A P (row3450 A P plan k))
noncomputable def extraIp3450(plan:ClausePlan3450 A)(k:A.α):A.α:=
  next3_3442 A P (next3_3442 A P (ip3450 A P plan k))
noncomputable def endRow3450(plan:ClausePlan3450 A)(k:A.α):A.α:=
  tripleAt3434 A P (extraRow3450 A P plan k) (var3450 A P plan k)
noncomputable def endIp3450(plan:ClausePlan3450 A)(k:A.α):A.α:=
  tripleAt3434 A P (extraIp3450 A P plan k) (var3450 A P plan k)
noncomputable def nextRow3450(plan:ClausePlan3450 A)(k:A.α):A.α:=
  sc M (A.add (sc M (next3_3442 A P (endRow3450 A P plan k))) (A.succ (var3450 A P plan k)))
noncomputable def nextIp3450(plan:ClausePlan3450 A)(k:A.α):A.α:=
  next3_3442 A P (endIp3450 A P plan k)

-- Represented paid schedule and exact local raw token/address data.
-- Does NOT assert any actual machine state or boundary frame. Only
-- raw input/word/schedule and local semantic flag updates are supplied.
structure ClauseSchedule3450(plan:ClausePlan3450 A)(n T F w width:A.α):Prop where
  varBound:∀k,ltP A k plan.count→ltP A (var3450 A P plan k) width
  paid:∀k,ltP A k plan.count→leP A (nextRow3450 A P plan k) T
  rowNext:∀k,ltP A k plan.count→ row3450 A P plan (A.succ k)=nextRow3450 A P plan k
  ipNext:∀k,ltP A k plan.count→ ip3450 A P plan (A.succ k)=nextIp3450 A P plan k
  signRaw:∀k,ltP A k plan.count→RawToken3442 A P n F (ip3450 A P plan k) 1 2 (if pos3450 A P plan k then 1 else 2)
  firstRaw:∀k,ltP A k plan.count→RawToken3442 A P n F (next3_3442 A P (ip3450 A P plan k)) 2 1 1
  strokeRaw:∀k,ltP A k plan.count→RawStrokeRun3434 A P n (extraIp3450 A P plan k) F (var3450 A P plan k)
  endRaw:∀k,ltP A k plan.count→RawToken3442 A P n F (endIp3450 A P plan k) 2 1 2
  hitStep:∀k,ltP A k plan.count→((M).bit (A.succ k) plan.hitFlags↔(M).bit k plan.hitFlags∨litTruth3450 A P plan w k)
  capStep:∀k,ltP A k plan.count→((M).bit (A.succ k) plan.capFlags↔(M).bit k plan.capFlags∨A.succ (var3450 A P plan k)=width)

include P in
theorem clauseAdvance3450(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)
    (plan:ClausePlan3450 A)(k n T origin W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseSchedule3450 A P plan n T F w width)
    (hk:ltP A k plan.count)(hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hPrev:ClauseBoundary3450 A P inside k (num M q) (num M b) n T origin W plan.rowA plan.rowB plan.ipA plan.ipB plan.hitFlags plan.capFlags):
    ClauseBoundary3450 A P inside (A.succ k) (num M q) (num M b) n T origin W plan.rowA plan.rowB plan.ipA plan.ipB plan.hitFlags plan.capFlags:=by
  obtain ⟨hit,cap,hHit,hCap,hFrame⟩:=hPrev
  let pos:=pos3450 A P plan k
  let sg:=if pos then 1 else 0
  obtain ⟨sign1,sign2,first,f1,f2,stroke,s1,s2,capS,rew,hPrelude,hLiteral,hStroke⟩:=hMachine hit cap pos
  have hsg:sg≤1:=by unfold sg; split <;> decide
  have hSign:RawToken3442 A P n F (ip3450 A P plan k) 1 2 (if sg=1 then 1 else 2):=by
    have hsign:=hSchedule.signRaw k hk
    cases hp:pos3450 A P plan k <;> simp [sg,pos,hp] at hsign ⊢ <;> exact hsign
  have hEnd:ltP A (A.add (sc M (next3_3442 A P (endRow3450 A P plan k))) (A.succ (var3450 A P plan k))) T:=by
    have hpay:=hSchedule.paid k hk
    unfold nextRow3450 at hpay
    rw [scEq3005 A P] at hpay
    exact (succ_le_lt A C _ _).mp hpay
  obtain ⟨newHit,newCap,hNewHit,hNewCap,hNewFrame⟩:=clauseLiteral3442 A P raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke s1 s2 sg hit cap capS rew inside
    n T origin (row3450 A P plan k) (ip3450 A P plan k) W F w width (var3450 A P plan k) hTrace hPrelude hLiteral hsg hStroke
    (hSchedule.varBound k hk) hWidth hSign (hSchedule.firstRaw k hk) (hSchedule.strokeRaw k hk) (hSchedule.endRaw k hk) hTape hFrame hEnd
  refine ⟨newHit,newCap,?_,?_,?_⟩
  · rw [hSchedule.hitStep k hk,←hHit,hNewHit]
    unfold litTruth3450
    cases hp:pos3450 A P plan k <;> simp [sg,pos,hp]
  · rw [hSchedule.capStep k hk,←hCap,hNewCap]
  · change EchoFrame3426 A P (num M q) (num M b) n T origin
      (row3450 A P plan (A.succ k)) W (num M (inside newHit newCap)) (ip3450 A P plan (A.succ k)) A.zero
    rw [hSchedule.rowNext k hk,hSchedule.ipNext k hk]
    exact hNewFrame

-- Full actual internally long clause, every boundary, no state/frame
-- at later literal supplied. Literal PA induction on object formula.
include P in
theorem clauseAll3450(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)
    (plan:ClausePlan3450 A)(n T origin W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseSchedule3450 A P plan n T F w width)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:ClauseBoundary3450 A P inside A.zero (num M q) (num M b) n T origin W plan.rowA plan.rowB plan.ipA plan.ipB plan.hitFlags plan.capFlags):
    ∀k,leP A k plan.count→ClauseBoundary3450 A P inside k (num M q) (num M b) n T origin W plan.rowA plan.rowB plan.ipA plan.ipB plan.hitFlags plan.capFlags:=by
  let ρ:=boundaryEnv3450 A plan.count (num M q) (num M b) n T origin W plan.rowA plan.rowB plan.ipA plan.ipB plan.hitFlags plan.capFlags
  have hb:feval E (Arithmetic.push A.zero ρ) (clauseBoundaryD3450 inside):=
    (clauseBoundaryExact3450 A P inside _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) (clauseBoundaryD3450 inside)):
      feval E (Arithmetic.push (A.succ k) ρ) (clauseBoundaryD3450 inside):=by
    apply (clauseBoundaryExact3450 A P inside _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k plan.count:=(succ_le_lt A C _ _).mp hk
    exact clauseAdvance3450 A P raw q b inside plan k n T origin W F w width hTrace hMachine hSchedule hlt hWidth hTape
      ((clauseBoundaryExact3450 A P inside _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt))
  intro k hk
  exact (clauseBoundaryExact3450 A P inside _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (expanded_induction A C (clauseBoundaryD3450 inside) ρ hb hs k) hk

#print axioms clauseAdvance3450
#print axioms clauseAll3450
end ATG.PAResearch.L3450
