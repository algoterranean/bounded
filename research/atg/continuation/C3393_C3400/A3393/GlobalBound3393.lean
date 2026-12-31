import PhaseBound3385
import ChooseBound3385
import CoreAction3385
namespace ATG.PAResearch.A3393
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3356 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3385
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "Q" q => affineI3356 A P (1018433,72) q

-- Actual special phases that alter provenance (choose, finish), rather
-- than staying in the same source state or source row.
include P in
theorem chooseBodyDest (ρ:A.Env)(s slot w v:Nat)(hs:s<3)(hslot:slot<slotCount3364 5)(hv:v<3)
    (hp:paramSem3380 A P ρ 5):DestOK A P ρ (oldDispatch3364 s 5 slot w v):=by
  have hh:slot<243:=hslot
  have hpl:ltP A (ρ 7) (ρ 8):=hp
  simp only [oldDispatch3364,Id.run,pure]
  split_ifs with hg
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · have hg':goodSide s v=true:=by simpa using hg
    exact leafLive A P ρ _ _ _ _ _ (chooseDestBound A P ρ ⟨s,hs⟩ slot v hh hv hg' hpl)

include P in
theorem finishBodyDest (ρ:A.Env)(s slot w v:Nat)(hs:s<3):DestOK A P ρ (oldDispatch3364 s 26 slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  split_ifs
  · exact leafTerm A P ρ 1 _ _ _ _ (by decide)
  · intro h
    obtain ⟨a,ha,_,hf⟩:=(branchActionExact3364 A P ρ 5 (finishCase s w v)).mp h
    exact finishDest A P ρ s w v a hs ha hf

-- Remaining ordinary phases will be supplied by D3396; this is the
-- exact hypothesis, restricted to the old literal phase formulas.
def StaticDest (ρ:A.Env):Prop:=∀s phase slot w v:Nat,
    s<3→phase<27→phase≠5→phase≠26→slot<slotCount3364 phase→w<3→v<3→
    paramSem3380 A P ρ phase→DestOK A P ρ (oldDispatch3364 s phase slot w v)

include P in
theorem allOldDest (ρ:A.Env)(hsd:StaticDest A P ρ)(s phase slot w v:Nat)
    (hs:s<3)(hphase:phase<27)(hslot:slot<slotCount3364 phase)(hw:w<3)(hv:v<3)
    (hp:paramSem3380 A P ρ phase):DestOK A P ρ (oldDispatch3364 s phase slot w v):=by
  by_cases h5:phase=5
  · subst phase;exact chooseBodyDest A P ρ s slot w v hs hslot hv hp
  by_cases h26:phase=26
  · subst phase;exact finishBodyDest A P ρ s slot w v hs
  exact hsd s phase slot w v hs hphase h5 h26 hslot hw hv hp

include P in
theorem membersDest (ρ:A.Env)(hsd:StaticDest A P ρ)(h:MemberCases A P ρ):
    leP A (ρ 0) (A.succ (Q (ρ 8))):=by
  unfold MemberCases at h
  rcases h with ⟨s,hs,i,hi,l,hl,w,hw,v,hv,h⟩|⟨m,hm,w,hw,v,hv,h⟩|⟨i,hi,s,hs,g,hg,w,hw,v,hv,h⟩|⟨g,hg,w,hw,v,hv,h⟩
  · obtain ⟨_,hp,_,_,hh⟩:=(oldCaseSem3380 A P _ s i l w v).mp h
    have hb:feval E ρ (oldDispatch3364 s i l w v):=by
      split at hh
      · exact hh.2
      · exact hh
    exact allOldDest A P ρ hsd s i l w v hs hi hl hw hv hp hb
  · exact arrivalDest A P ρ m w v ((arrivalCaseSem3380 A P _ m w v).mp h).2.2.2.2
  · exact cleanupDest A P ρ i s g w v hs hg ((cleanupCaseSem3380 A P _ i s g w v).mp h).2.2.2.2
  · exact cleanupDest A P ρ 2 0 g w v (by decide) hg ((cleanupCaseSem3380 A P _ 2 0 g w v).mp h).2.2.2.2

include P in
theorem closeDest (f:DFormula)(hm:∀ρ,feval E ρ f→MemberCases A P ρ)(ρ:A.Env)
    (hsd:∀p z,StaticDest A P (openEnv3380 A ρ p z))
    (h:feval E ρ (closeFormula3364 f)):leP A (ρ 0) (A.succ (Q (ρ 7))):=by
  obtain ⟨p,z,hp⟩:=(openedLiteral3380 A P ρ f).mp h
  exact membersDest A P _ (hsd p z) (hm _ hp)

include P in
theorem actualCoreDest (ρ:A.Env)(hsd:∀p z,StaticDest A P (openEnv3380 A ρ p z))
    (h:feval E ρ coreRowD3364):leP A (ρ 0) (A.succ (Q (ρ 7))):=by
  exact closeDest A P literalCoreRow3364 (fun σ => (literalMembers3380 A P σ).mp) ρ hsd h

#print axioms chooseBodyDest
#print axioms finishBodyDest
#print axioms allOldDest
#print axioms membersDest
#print axioms closeDest
#print axioms actualCoreDest
end ATG.PAResearch.A3393
