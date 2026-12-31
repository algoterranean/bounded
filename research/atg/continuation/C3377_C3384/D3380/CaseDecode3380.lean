import BlockBound3372
import ClosedRow3364
namespace ATG.PAResearch.D3380
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.L3229
open Arithmetic (teval feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

-- Exact finite disjunction membership, not a new relation replacing
-- literalCoreRow3364. Only the fixed grammar tags/slots are enumerated.
theorem oldMembers3380(f:DFormula):
    f∈oldCases3364↔∃side,side<3∧∃phase,phase<27∧∃slot,slot<slotCount3364 phase∧
      ∃w,w<3∧∃v,v<3∧oldRowCase3364 side phase slot w v=f:=by
  simp [oldCases3364,List.mem_flatMap,List.mem_map]

theorem outerMembers3380(f:DFormula):
    f∈outerCases3364↔
    (∃mv,(mv=0∨mv=2)∧∃w,w<3∧∃v,v<3∧arrivalRowCase3364 mv w v=f)∨
    (∃phase,phase<2∧∃side,side<3∧∃sg,sg<2∧∃w,w<3∧∃v,v<3∧cleanupRowCase3364 phase side sg w v=f)∨
    (∃sg,sg<2∧∃w,w<3∧∃v,v<3∧cleanupRowCase3364 2 0 sg w v=f):=by
  simp [outerCases3364,List.mem_flatMap,List.mem_map,List.mem_append,or_assoc]

include P in
theorem literalMembers3380(ρ:A.Env):
    feval E ρ literalCoreRow3364↔
    (∃side,side<3∧∃phase,phase<27∧∃slot,slot<slotCount3364 phase∧
      ∃w,w<3∧∃v,v<3∧feval E ρ (oldRowCase3364 side phase slot w v))∨
    (∃mv,(mv=0∨mv=2)∧∃w,w<3∧∃v,v<3∧feval E ρ (arrivalRowCase3364 mv w v))∨
    (∃phase,phase<2∧∃side,side<3∧∃sg,sg<2∧∃w,w<3∧∃v,v<3∧feval E ρ (cleanupRowCase3364 phase side sg w v))∨
    (∃sg,sg<2∧∃w,w<3∧∃v,v<3∧feval E ρ (cleanupRowCase3364 2 0 sg w v)):=by
  change feval E ρ (disjRows3364 (oldCases3364++outerCases3364))↔_
  rw [disjRowsExact3364 A P]
  constructor
  · rintro ⟨f,hf,h⟩
    rcases List.mem_append.mp hf with hf|hf
    · obtain ⟨s,hs,i,hi,l,hl,w,hw,v,hv,he⟩:=(oldMembers3380 f).mp hf
      exact Or.inl ⟨s,hs,i,hi,l,hl,w,hw,v,hv,he.symm ▸ h⟩
    · rcases (outerMembers3380 f).mp hf with ⟨m,hm,w,hw,v,hv,he⟩|⟨i,hi,s,hs,g,hg,w,hw,v,hv,he⟩|⟨g,hg,w,hw,v,hv,he⟩
      · exact Or.inr (Or.inl ⟨m,hm,w,hw,v,hv,he.symm ▸ h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i,hi,s,hs,g,hg,w,hw,v,hv,he.symm ▸ h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨g,hg,w,hw,v,hv,he.symm ▸ h⟩))
  · rintro (⟨s,hs,i,hi,l,hl,w,hw,v,hv,h⟩|⟨m,hm,w,hw,v,hv,h⟩|⟨i,hi,s,hs,g,hg,w,hw,v,hv,h⟩|⟨g,hg,w,hw,v,hv,h⟩)
    · exact ⟨_,List.mem_append_left _ ((oldMembers3380 _).mpr ⟨s,hs,i,hi,l,hl,w,hw,v,hv,rfl⟩),h⟩
    · exact ⟨_,List.mem_append_right _ ((outerMembers3380 _).mpr (Or.inl ⟨m,hm,w,hw,v,hv,rfl⟩)),h⟩
    · exact ⟨_,List.mem_append_right _ ((outerMembers3380 _).mpr (Or.inr (Or.inl ⟨i,hi,s,hs,g,hg,w,hw,v,hv,rfl⟩))),h⟩
    · exact ⟨_,List.mem_append_right _ ((outerMembers3380 _).mpr (Or.inr (Or.inr ⟨g,hg,w,hw,v,hv,rfl⟩))),h⟩

-- Exact old-row address term in actual PA model.
include P in
theorem stExact3380(ρ:A.Env)(side phase rad slot:Nat):
    teval E ρ (st side phase rad slot)=
    A.add (affineI3356 A P (addAff3356 (339477*side,18*side) (oldOff3364 phase)) (ρ 8))
      (A.add (A.mul (num M rad) (ρ 7)) (num M slot)):=by
  unfold st indexT3364 scale3364
  simp only [Arithmetic.teval,affineTExact3356 A P,coeffTExact3356 A P]
  rfl

def paramSem3380(ρ:A.Env)(phase:Nat):Prop:=
  if phase==0 || phase==6 then ρ 7=A.zero
  else if phase<14 then ltP A (ρ 7) (ρ 8) else ltP A (ρ 7) (A.mul (ρ 8) (num M 972))
include P in
theorem paramSemExact3380(ρ:A.Env)(phase:Nat):
    feval E ρ (paramGuard3364 phase)↔paramSem3380 A P ρ phase:=by
  unfold paramGuard3364 paramSem3380
  split
  · rw [eqNumEval3101 A P];rfl
  · split
    · rw [Arithmetic.dlt_eval E H];rfl
    · rw [Arithmetic.dlt_eval E H]
      simp only [Arithmetic.teval,coeffTExact3356 A P];rfl

include P in
theorem scanSemExact3380(ρ:A.Env)(w v:Nat):
    feval E ρ (scanGuard3364 w v)↔ρ 14=num M w∧ρ 15=num M v:=by
  unfold scanGuard3364
  rw [Arithmetic.dand_eval,eqNumEval3101 A P,eqNumEval3101 A P];rfl

include P in
theorem oldCaseSem3380(ρ:A.Env)(side phase slot w v:Nat):
    feval E ρ (oldRowCase3364 side phase slot w v)↔
    ρ 13=teval E ρ (st side phase (slotRad3364 phase) slot)∧
    paramSem3380 A P ρ phase∧ρ 14=num M w∧ρ 15=num M v∧
    (if phase==26 && goodSide side v then
       destRel3229 A P (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 7) (ρ 12)∧feval E ρ (oldDispatch3364 side phase slot w v)
     else feval E ρ (oldDispatch3364 side phase slot w v)):=by
  unfold oldRowCase3364
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,paramSemExact3380 A P,
      Arithmetic.dand_eval,scanSemExact3380 A P]
  change (ρ 13=teval E ρ (st side phase (slotRad3364 phase) slot)∧
      paramSem3380 A P ρ phase∧(ρ 14=num M w∧ρ 15=num M v)∧_)↔_
  split <;> simp_all only [Arithmetic.dand_eval,sourceDestGuardExact3364 A P,and_assoc]

#print axioms oldMembers3380
#print axioms outerMembers3380
#print axioms literalMembers3380
#print axioms stExact3380
#print axioms paramSemExact3380
#print axioms scanSemExact3380
#print axioms oldCaseSem3380
end ATG.PAResearch.D3380
