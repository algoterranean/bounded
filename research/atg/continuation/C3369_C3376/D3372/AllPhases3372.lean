import LocalTotal3372
namespace ATG.PAResearch.D3372
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (teval feval)
set_option maxHeartbeats 12000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

def SourceReady3372(ρ:A.Env):Prop:=
  ∀j:Nat,j<11→∃v,leP A v (num M 2)∧pairAtI M (ρ 10)
    (actionAtI M (ρ 8) (ρ 9) (ρ 7) (num M j)) v

include P in
theorem sourceReady_of_static3372(ρ:A.Env)
    (h:Eval M (fun i=>if i=0 then ρ 8 else ρ 9)
      (fun i=>if i=0 then ρ 10 else ρ 11) (staticFormula .decision))
    (hr:ltP A (ρ 7) (A.mul (ρ 8) (num M 972))):
    SourceReady3372 A P ρ:=by
  intro j hj
  have hj':ltP A (num M j) (num M 11):=by
    rw [numSucc2973 A P 10]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P j 10 (by omega))
  obtain ⟨v,hb,ha,_⟩:=(actualCodeDecode3229 A P _ _ _ _ _ h hr).2 _ hj'
  exact ⟨v,hb,ha⟩

include P in
theorem finishPlanned3372(ρ:A.Env)(side w v mv:Nat)
    (hz:leP A (ρ 12) (A.succ (ρ 8))):
    Planned3372 A P ρ (finishCase side w v mv):=by
  unfold finishCase
  apply destPlanned3372
  · simp [tail3372,pT,qT,zT]
  · simp [tail3372,pT,qT,zT]
  · exact hz
  all_goals
    split <;> try split
    all_goals apply leafPlanned3372
    all_goals simp [tail3372,zT,qT]

include P in
theorem arrivalPlanned3372(ρ:A.Env)(mv w v:Nat)
    (hz:leP A (ρ 7) (A.succ (ρ 8))):
    Planned3372 A P ρ (arrivalD3364 mv w v):=by
  unfold arrivalD3364
  apply destPlanned3372
  · simp [tail3372,pT,qT,zT]
  · simp [tail3372,pT,qT,zT]
  · exact hz
  · apply leafPlanned3372; simp [tail3372,pT,qT]
  · split <;> apply leafPlanned3372 <;> simp
  · split <;> apply leafPlanned3372 <;> simp

include P in
theorem cleanupPlanned3372(ρ:A.Env)(phase side sign w v:Nat):
    Planned3372 A P ρ (cleanupD3364 phase side sign w v):=by
  unfold cleanupD3364
  split_ifs <;> apply leafPlanned3372 <;> simp

-- Every genuine decoded old phase has one literal output row. This
-- theorem is about the actual oldDispatch formula, not a proxy.
-- SourceReady is required only for the data-dependent phases; the
-- packed row decoder supplies it in all valid source-row contexts.
include P in
theorem everyOldPhase3372(ρ:A.Env)(side phase slot w v:Nat)
    (hp:phase<27)(hslot:slot<slotCount3364 phase)
    (hsrc:SourceReady3372 A P ρ)(hz:leP A (ρ 12) (A.succ (ρ 8))):
    Planned3372 A P ρ (oldDispatch3364 side phase slot w v):=by
  have hphase:phase=0∨phase=1∨phase=2∨phase=3∨phase=4∨phase=5∨phase=6∨phase=7∨phase=8∨phase=9∨
      phase=10∨phase=11∨phase=12∨phase=13∨phase=14∨phase=15∨phase=16∨phase=17∨phase=18∨phase=19∨
      phase=20∨phase=21∨phase=22∨phase=23∨phase=24∨phase=25∨phase=26:=by omega
  rcases hphase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [oldDispatch3364,Id.run,pure]
  all_goals split_ifs
  all_goals try (apply leafPlanned3372; simp [tail3372,pT,qT,zT])
  all_goals
    apply actionPlanned3372
    · apply hsrc
      simp [slotCount3364,slotRad3364] at hslot
      omega
    · intro a ha
      try split_ifs
      all_goals first | (apply leafPlanned3372; simp [tail3372,pT,qT,zT]) | (apply finishPlanned3372; exact hz)

#print axioms sourceReady_of_static3372
#print axioms finishPlanned3372
#print axioms arrivalPlanned3372
#print axioms cleanupPlanned3372
#print axioms everyOldPhase3372
end ATG.PAResearch.D3372
