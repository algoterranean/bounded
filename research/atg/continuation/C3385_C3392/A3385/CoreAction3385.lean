import CoreAdapter3377
import ShapeCase3380
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3369 ATG.PAResearch.A3377
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def MemberCases (ρ:A.Env):Prop:=
    (∃side,side<3∧∃phase,phase<27∧∃slot,slot<slotCount3364 phase∧
      ∃w,w<3∧∃v,v<3∧feval E ρ (oldRowCase3364 side phase slot w v))∨
    (∃mv,(mv=0∨mv=2)∧∃w,w<3∧∃v,v<3∧feval E ρ (arrivalRowCase3364 mv w v))∨
    (∃phase,phase<2∧∃side,side<3∧∃sg,sg<2∧∃w,w<3∧∃v,v<3∧feval E ρ (cleanupRowCase3364 phase side sg w v))∨
    (∃sg,sg<2∧∃w,w<3∧∃v,v<3∧feval E ρ (cleanupRowCase3364 2 0 sg w v))

include P in
theorem membersLegal (ρ:A.Env)(u:Outputs3372 A.α)
    (h:MemberCases A P (setOut3372 A ρ u)):
    leP A u.w0 (num M 2)∧leP A u.w1 (num M 2)∧
    u.im=num M 1∧leP A u.m0 (num M 2)∧leP A u.m1 (num M 2)∧u.out=num M 0:=by
  unfold MemberCases at h
  rcases h with ⟨s,hs,i,hi,l,hl,w,hw,v,hv,h⟩|⟨m,hm,w,hw,v,hv,h⟩|⟨i,hi,s,hs,g,hg,w,hw,v,hv,h⟩|⟨g,hg,w,hw,v,hv,h⟩
  · obtain ⟨_,_,_,_,hh⟩:=(oldCaseSem3380 A P _ s i l w v).mp h
    have hb:feval E (setOut3372 A ρ u) (oldDispatch3364 s i l w v):=by
      split at hh
      · exact hh.2
      · exact hh
    exact everyOldActions3372 A P ρ s i l w v hi hl hw hv u hb
  · exact arrivalLegal3372 A P ρ m w v hw hv u ((arrivalCaseSem3380 A P _ m w v).mp h).2.2.2.2
  · exact cleanupLegal3372 A P ρ i s g w v hw hv u ((cleanupCaseSem3380 A P _ i s g w v).mp h).2.2.2.2
  · exact cleanupLegal3372 A P ρ 2 0 g w v hw hv u ((cleanupCaseSem3380 A P _ 2 0 g w v).mp h).2.2.2.2

theorem openSetOut (ρ:A.Env)(p z:A.α)(u:Outputs3372 A.α):
    openEnv3380 A (setOut3372 A ρ u) p z=setOut3372 A (openEnv3380 A ρ p z) u:=by
  funext i
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl

include P in
theorem closeActions (f:DFormula)(hm:∀ρ,feval E ρ f→MemberCases A P ρ)(ρ:A.Env):
    ActionsLegal3372 A P ρ (closeFormula3364 f):=by
  intro u h
  obtain ⟨p,z,hp⟩:=(openedLiteral3380 A P (setOut3372 A ρ u) f).mp h
  rw [openSetOut A] at hp
  exact membersLegal A P (openEnv3380 A ρ p z) u (hm _ hp)

include P in
theorem actualCoreActions (ρ:A.Env):ActionsLegal3372 A P ρ coreRowD3364:=by
  exact closeActions A P literalCoreRow3364 (fun σ => (literalMembers3380 A P σ).mp) ρ

#print axioms membersLegal
#print axioms openSetOut
#print axioms closeActions
#print axioms actualCoreActions
end ATG.PAResearch.A3385
