import LocalTotal3372
namespace ATG.PAResearch.D3372
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

def ActionsLegal3372(ρ:A.Env)(f:DFormula):Prop:=
  ∀u:Outputs3372 A.α,feval E (setOut3372 A ρ u) f→
    leP A u.w0 (num M 2)∧leP A u.w1 (num M 2)∧
    u.im=num M 1∧leP A u.m0 (num M 2)∧leP A u.m1 (num M 2)∧u.out=num M 0

include P in
theorem leafLegal3372(ρ:A.Env)(d:PATerm)(w v m0 m1:Nat)
    (hw:w<3)(hv:v<3)(hm0:m0<3)(hm1:m1<3):
    ActionsLegal3372 A P ρ (outD3364 d w v m0 m1):=by
  intro u h
  rw [outExact3364 A P] at h
  change u.d=_∧u.w0=num M w∧u.w1=num M v∧u.im=num M 1∧
    u.m0=num M m0∧u.m1=num M m1∧u.out=num M 0 at h
  rcases h with ⟨_,h0,h1,hi,h2,h3,ho⟩
  rw [h0,h1,hi,h2,h3,ho]
  exact ⟨numMono2965 A P _ _ (by omega),numMono2965 A P _ _ (by omega),rfl,
    numMono2965 A P _ _ (by omega),numMono2965 A P _ _ (by omega),rfl⟩

include P in
theorem actionLegal3372(ρ:A.Env)(j:Nat)(f:Nat→DFormula)
    (h:∀a,a<3→ActionsLegal3372 A P ρ (f a)):
    ActionsLegal3372 A P ρ (branchAction j f):=by
  intro u hu
  obtain ⟨a,ha,_,hf⟩:=(branchActionExact3364 A P _ j f).mp hu
  exact h a ha u hf

include P in
theorem destLegal3372(ρ:A.Env)(z q:PATerm)(f g h:DFormula)
    (hf:ActionsLegal3372 A P ρ f)(hg:ActionsLegal3372 A P ρ g)(hh:ActionsLegal3372 A P ρ h):
    ActionsLegal3372 A P ρ (destTree3372 z q f g h):=by
  intro u hu
  unfold destTree3372 at hu
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval] at hu
  rcases hu with h|h|h
  · exact hf u h.2
  · exact hg u h.2
  · exact hh u h.2

include P in
theorem finishLegal3372(ρ:A.Env)(side w v mv:Nat)(hw:w<3)(hv:v<3)(hm:mv<3):
    ActionsLegal3372 A P ρ (finishCase side w v mv):=by
  unfold finishCase
  apply destLegal3372
  all_goals split <;> try split
  all_goals apply leafLegal3372 <;> omega

-- All physical action fields are legal in every actual old decoded
-- phase, independently of destination bounds and source validity.
include P in
theorem everyOldActions3372(ρ:A.Env)(side phase slot w v:Nat)
    (hp:phase<27)(hs:slot<slotCount3364 phase)(hw:w<3)(hv:v<3):
    ActionsLegal3372 A P ρ (oldDispatch3364 side phase slot w v):=by
  have hphase:phase=0∨phase=1∨phase=2∨phase=3∨phase=4∨phase=5∨phase=6∨phase=7∨phase=8∨phase=9∨
      phase=10∨phase=11∨phase=12∨phase=13∨phase=14∨phase=15∨phase=16∨phase=17∨phase=18∨phase=19∨
      phase=20∨phase=21∨phase=22∨phase=23∨phase=24∨phase=25∨phase=26:=by omega
  rcases hphase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [oldDispatch3364,Id.run,pure]
  all_goals split_ifs
  all_goals try (apply leafLegal3372 <;> first | omega | (interval_cases slot <;> decide))
  all_goals
    apply actionLegal3372
    intro a ha
    try split_ifs
    all_goals first | (apply leafLegal3372 <;> omega) | (apply finishLegal3372 <;> omega)

include P in
theorem arrivalLegal3372(ρ:A.Env)(mv w v:Nat)(hw:w<3)(hv:v<3):
    ActionsLegal3372 A P ρ (arrivalD3364 mv w v):=by
  unfold arrivalD3364
  apply destLegal3372
  all_goals try split
  all_goals apply leafLegal3372 <;> omega

include P in
theorem cleanupLegal3372(ρ:A.Env)(phase side sign w v:Nat)(hw:w<3)(hv:v<3):
    ActionsLegal3372 A P ρ (cleanupD3364 phase side sign w v):=by
  unfold cleanupD3364
  split_ifs <;> apply leafLegal3372 <;> omega

#print axioms leafLegal3372
#print axioms actionLegal3372
#print axioms destLegal3372
#print axioms finishLegal3372
#print axioms everyOldActions3372
#print axioms arrivalLegal3372
#print axioms cleanupLegal3372
end ATG.PAResearch.D3372
