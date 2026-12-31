import DecodedShape3380
import OuterSem3380
import ClosedRow3364
namespace ATG.PAResearch.D3380
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.L3229
open Arithmetic (teval feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

-- The actual existential closure's variable renaming made explicit;
-- external 0..13 are unchanged in order, with p and z inserted.
def openEnv3380(ρ:A.Env)(p z:A.α):A.Env
 | 0=>ρ 0 | 1=>ρ 1 | 2=>ρ 2 | 3=>ρ 3 | 4=>ρ 4 | 5=>ρ 5 | 6=>ρ 6
 | 7=>p | 8=>ρ 7 | 9=>ρ 8 | 10=>ρ 9 | 11=>ρ 10 | 12=>z
 | i+13=>ρ (i+11)

include P in
theorem openEnvExact3380(ρ:A.Env)(p z:A.α):
    Arithmetic.envT E (Arithmetic.push z (Arithmetic.push p ρ)) closedMap3364=openEnv3380 A ρ p z:=by
  funext i
  by_cases hi:i<13
  · interval_cases i <;> rfl
  · have he:i=i-13+13:=by omega
    rw [he]
    unfold Arithmetic.envT closedMap3364
    simp [show ¬i-13+13<7 by omega,show i-13+13≠7 by omega,
      show ¬i-13+13<12 by omega,show i-13+13≠12 by omega]
    rfl

include P in
theorem openedLiteral3380(ρ:A.Env)(f:DFormula):
    feval E ρ (closeFormula3364 f)↔∃p z,feval E (openEnv3380 A ρ p z) f:=by
  rw [closeFormulaExact3364 A P ρ f]
  constructor <;> rintro ⟨p,z,h⟩
  · exact ⟨p,z,by rw [←openEnvExact3380 A P];exact h⟩
  · exact ⟨p,z,by rw [openEnvExact3380 A P];exact h⟩

def paramOf3380:Shape3380 A.α→A.α
 | .old _ _ _ p=>p
 | .arrive _ p=>p
 | _=>A.zero

def caseFor3380(s:Shape3380 A.α)(w v:Nat):DFormula:=
  match s with
  | .old side phase slot _=>oldRowCase3364 side.val phase.val slot w v
  | .arrive m _=>arrivalRowCase3364 (2*m.val) w v
  | .clean ph side sg=>cleanupRowCase3364 ph.val side.val sg.val w v
  | .qrew sg=>cleanupRowCase3364 2 0 sg.val w v

def bodyFor3380(s:Shape3380 A.α)(w v:Nat):DFormula:=
  match s with
  | .old side phase slot _=>oldDispatch3364 side.val phase.val slot w v
  | .arrive m _=>arrivalD3364 (2*m.val) w v
  | .clean ph side sg=>cleanupD3364 ph.val side.val sg.val w v
  | .qrew sg=>cleanupD3364 2 0 sg.val w v

def needsDest3380(s:Shape3380 A.α)(v:Nat):Bool:=
  match s with
  | .old side phase _ _=>phase.val==26 && goodSide side.val v
  | _=>false

def destNeeded3380(ρ:A.Env)(s:Shape3380 A.α)(v:Nat)(z:A.α):Prop:=
  if needsDest3380 A s v then destRel3229 A P (ρ 7) (ρ 8) (ρ 9) (ρ 10) (paramOf3380 A s) z else True

-- Exact formula guard for the selected old phase. This deliberately
-- leaves outer cases to their respective (separately checked) guard lemma.
include P in
theorem oldShapeCase3380(ρ:A.Env)(side:Fin 3)(phase:Fin 27)(slot:Nat)(p z:A.α)(w v:Nat)
    (hs:slot<slotCount3364 phase.val)
    (hw:ρ 12=num M w)(hv:ρ 13=num M v):
    feval E (openEnv3380 A ρ p z) (oldRowCase3364 side.val phase.val slot w v)↔
      shapeAt3380 A P (ρ 7) (ρ 11) (.old side phase slot p)∧
      destNeeded3380 A P ρ (.old side phase slot p) v z∧
      feval E (openEnv3380 A ρ p z) (oldDispatch3364 side.val phase.val slot w v):=by
  rw [oldCaseSem3380 A P,stExact3380 A P]
  unfold shapeAt3380 validShape3380 paramSem3380 destNeeded3380 needsDest3380 paramOf3380
  simp only [openEnv3380,shapeIdx3380,shapeLoc3380,oldIdxOff3380,hw,hv,true_and]
  simp only [mul_comm A C (ρ 7) (num M 972),hs,true_and]
  by_cases hh:(phase.val==26 && goodSide side.val v)=true
  · simp only [if_pos hh];tauto
  · simp only [if_neg hh,true_and];tauto

include P in
theorem arrivalShapeCase3380(ρ:A.Env)(m:Fin 2)(p z:A.α)(w v:Nat)
    (hw:ρ 12=num M w)(hv:ρ 13=num M v):
    feval E (openEnv3380 A ρ p z) (arrivalRowCase3364 (2*m.val) w v)↔
      shapeAt3380 A P (ρ 7) (ρ 11) (.arrive m p)∧
      feval E (openEnv3380 A ρ p z) (arrivalD3364 (2*m.val) w v):=by
  rw [arrivalCaseSem3380 A P,arrivalOffsetExact3380 A P]
  unfold shapeAt3380 validShape3380
  have hm:=m.isLt
  have he:predictedOff3372 (81+m.val)=(1018431+(2*m.val)/2,54+2*((2*m.val)/2)):=by
    have h0:¬81+m.val<81:=by omega
    have h1:81+m.val<83:=by omega
    simp [predictedOff3372,h0,h1]
  simp only [shapeIdx3380,shapeLoc3380,he,arrivalSizeExact3380 A P,openEnv3380,hw,hv,true_and]
  tauto

include P in
theorem cleanShapeCase3380(ρ:A.Env)(ph:Fin 2)(side:Fin 3)(sg:Fin 2)(z:A.α)(w v:Nat)
    (hw:ρ 12=num M w)(hv:ρ 13=num M v):
    feval E (openEnv3380 A ρ A.zero z) (cleanupRowCase3364 ph.val side.val sg.val w v)↔
      shapeAt3380 A P (ρ 7) (ρ 11) (.clean ph side sg)∧
      feval E (openEnv3380 A ρ A.zero z) (cleanupD3364 ph.val side.val sg.val w v):=by
  rw [cleanupCaseSem3380 A P,if_pos ph.isLt,clearOffsetExact3380 A P]
  unfold shapeAt3380 validShape3380
  have he:predictedOff3372 (83+ph.val)=(1018433,58+6*ph.val):=by
    have hi:=ph.isLt
    have h:ph.val=0∨ph.val=1:=by omega
    rcases h with h|h <;> rw [h] <;> rfl
  simp [shapeIdx3380,shapeLoc3380,he,openEnv3380,hw,hv]

include P in
theorem qrewShapeCase3380(ρ:A.Env)(sg:Fin 2)(z:A.α)(w v:Nat)
    (hw:ρ 12=num M w)(hv:ρ 13=num M v):
    feval E (openEnv3380 A ρ A.zero z) (cleanupRowCase3364 2 0 sg.val w v)↔
      shapeAt3380 A P (ρ 7) (ρ 11) (.qrew sg)∧
      feval E (openEnv3380 A ρ A.zero z) (cleanupD3364 2 0 sg.val w v):=by
  rw [cleanupCaseSem3380 A P,if_neg (by decide : ¬2<2),qrewOffsetExact3380 A P]
  unfold shapeAt3380 validShape3380
  change (ρ 11=A.add (affineI3356 A P (1018433,70) (ρ 7)) (num M sg.val)∧A.zero=A.zero∧
    ρ 12=num M w∧ρ 13=num M v∧_)↔_
  simp [shapeIdx3380,shapeLoc3380,predictedOff3372,hw,hv]

#print axioms openEnvExact3380
#print axioms openedLiteral3380
#print axioms oldShapeCase3380
#print axioms arrivalShapeCase3380
#print axioms cleanShapeCase3380
#print axioms qrewShapeCase3380
end ATG.PAResearch.D3380
