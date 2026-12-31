import SelectCases3388
import NoZ3380
import AllPhases3372
namespace ATG.PAResearch.D3388
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380
open ATG.PAResearch.L3229 ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

def SourceValid3388(ρ:A.Env):Prop:=
  Eval M (fun i=>if i=0 then ρ 7 else ρ 8)
    (fun i=>if i=0 then ρ 9 else ρ 10) (staticFormula .decision)

theorem openSetOut3388(ρ:A.Env)(u:Outputs3372 A.α)(p z:A.α):
    openEnv3380 A (setOut3372 A ρ u) p z=setOut3372 A (openEnv3380 A ρ p z) u:=by
  funext i
  by_cases hi:i<13
  · interval_cases i <;> rfl
  · have he:i=i-13+13:=by omega
    rw [he];rfl

theorem openNoZ3388(ρ:A.Env)(p z z':A.α):
    sameNoZ3380 A (openEnv3380 A ρ p z) (openEnv3380 A ρ p z'):=by
  intro i hi
  by_cases hb:i<13
  · interval_cases i <;> first | rfl | contradiction
  · have he:i=i-13+13:=by omega
    rw [he];rfl

include P in
theorem oldSourceBound3388(q p:A.α)(i:Fin 27)
    (hq:ltP A A.zero q)
    (hp:if i.val==0 || i.val==6 then p=A.zero
       else if i.val<14 then ltP A p q else ltP A p (A.mul (num M 972) q)):
    ltP A p (A.mul q (num M 972)):=by
  have hle:leP A q (A.mul q (num M 972)):=by
    have h:=mul_mono_left A C _ _ q (numMono2965 A P 1 972 (by decide))
    rw [show num M 1=oneA A from zero_add A C _,mul_comm A C q _,one_mul A C] at h
    exact h
  by_cases hc:(i.val==0 || i.val==6)=true
  · have hp0:p=A.zero:=by simpa [hc] using hp
    rw [hp0];exact lt_le_trans A C _ _ _ hq hle
  · rw [if_neg hc] at hp
    by_cases hread:i.val<14
    · exact lt_le_trans A C _ _ _ (by simpa [hread] using hp) hle
    · rw [mul_comm A C q _];simpa [hread] using hp

include P in
theorem chooseDest3388(ρ:A.Env)(s:Shape3380 A.α)(v:Nat)
    (hq:ltP A A.zero (ρ 7))(hsrc:SourceValid3388 A P ρ)
    (hs:validShape3380 A P (ρ 7) s):
    ∃z:A.α,destNeeded3380 A P ρ s v z∧leP A z (A.succ (ρ 7))∧
      ∀z',destNeeded3380 A P ρ s v z'→needsDest3380 A s v=false∨z'=z:=by
  by_cases h:needsDest3380 A s v=true
  · cases s with
    | old side phase slot p=>
      have hr:=oldSourceBound3388 A P (ρ 7) p phase hq hs.2
      obtain ⟨z,hz,hu⟩:=(actualCodeDecode3229 A P (ρ 7) (ρ 8) (ρ 9) (ρ 10) p hsrc hr).1
      refine ⟨z,?_,hz.1,?_⟩
      · simpa [destNeeded3380,h,paramOf3380] using hz
      · intro z' hz'
        exact Or.inr (hu z' (by simpa [destNeeded3380,h,paramOf3380] using hz'))
    | arrive _ _=>simp [needsDest3380] at h
    | clean _ _ _=>simp [needsDest3380] at h
    | qrew _=>simp [needsDest3380] at h
  · have hf:needsDest3380 A s v=false:=Bool.eq_false_of_not_eq_true h
    refine ⟨A.zero,by simp [destNeeded3380,hf],zero_le A C _,?_⟩
    intro z' _
    exact Or.inl hf

include P in
theorem bodyPlanned3388(ρ:A.Env)(s:Shape3380 A.α)(z:A.α)(w v:Nat)
    (hq:ltP A A.zero (ρ 7))(hsrc:SourceValid3388 A P ρ)
    (hs:validShape3380 A P (ρ 7) s)(hz:leP A z (A.succ (ρ 7))):
    Planned3372 A P (openEnv3380 A ρ (paramOf3380 A s) z) (bodyFor3380 A s w v):=by
  cases s with
  | old side phase slot p=>
    have hr:=oldSourceBound3388 A P (ρ 7) p phase hq hs.2
    have hready:=sourceReady_of_static3372 A P (openEnv3380 A ρ p z) hsrc hr
    exact everyOldPhase3372 A P _ side.val phase.val slot w v phase.isLt hs.1 hready hz
  | arrive m p=>
    have hp:=hs
    change ltP A p (affineI3356 A P (1,2) (ρ 7)) at hp
    rw [arrivalSizeExact3380 A P] at hp
    exact arrivalPlanned3372 A P (openEnv3380 A ρ p z) (2*m.val) w v ((lt_succ_le A C _ _).mp hp)
  | clean ph side sg=>exact cleanupPlanned3372 A P _ ph.val side.val sg.val w v
  | qrew sg=>exact cleanupPlanned3372 A P _ 2 0 sg.val w v

include P in
theorem bodyNoZ3388(ρ:A.Env)(s:Shape3380 A.α)(z z':A.α)(w v:Nat)
    (h:needsDest3380 A s v=false):
    feval E (openEnv3380 A ρ (paramOf3380 A s) z) (bodyFor3380 A s w v)↔
      feval E (openEnv3380 A ρ (paramOf3380 A s) z') (bodyFor3380 A s w v):=by
  have henv:=openNoZ3388 A ρ (paramOf3380 A s) z z'
  cases s with
  | old side phase slot p=>
    have hf:phase.val≠26∨goodSide side.val v=false:=by
      by_cases he:phase.val=26
      · right;simpa [needsDest3380,he] using h
      · exact Or.inl he
    exact oldNoZ3380 A P _ _ henv side.val phase.val slot w v phase.isLt hf
  | arrive m p=>exact arrivalNoZ3380 A P _ _ henv (2*m.val) w v
  | clean ph side sg=>exact cleanupNoZ3380 A P _ _ henv ph.val side.val sg.val w v
  | qrew sg=>exact cleanupNoZ3380 A P _ _ henv 2 0 sg.val w v

-- The globally unique selected body output plan. Actual source data,
-- old/arrival/cleanup shapes and active finish z are closed.
include P in
theorem selectedPlan3388(ρ:A.Env)(w v:Nat)
    (hq:ltP A A.zero (ρ 7))(hsrc:SourceValid3388 A P ρ)
    (hx:ltP A (ρ 11) (affineI3356 A P (1018433,72) (ρ 7))):
    ∃o:Outputs3372 A.α,∀u:Outputs3372 A.α,
      Selected3388 A P (setOut3372 A ρ u) w v↔u=o:=by
  obtain ⟨s,hs⟩:=shapeExists3380 A P (ρ 7) (ρ 11) hx
  obtain ⟨z,hz,hzb,hu⟩:=chooseDest3388 A P ρ s v hq hsrc hs.1
  obtain ⟨o,ho⟩:=bodyPlanned3388 A P ρ s z w v hq hsrc hs.1 hzb
  refine ⟨o,?_⟩
  intro u
  constructor
  · rintro ⟨s',z',hs',hz',hb'⟩
    have hs0:shapeAt3380 A P (ρ 7) (ρ 11) s':=hs'
    have he:=shapeUnique3380 A P _ _ s' s hs0 hs
    subst s'
    have hz0:destNeeded3380 A P ρ s v z':=hz'
    rw [openSetOut3388 A ρ u] at hb'
    rcases hu z' hz0 with hfalse|he
    · have hbody:=bodyNoZ3388 A P (setOut3372 A ρ u) s z' z w v hfalse
      rw [openSetOut3388 A ρ u,openSetOut3388 A ρ u] at hbody
      exact (ho u).mp (hbody.mp hb')
    · subst z'
      exact (ho u).mp hb'
  · intro hh
    refine ⟨s,z,hs,hz,?_⟩
    rw [openSetOut3388 A ρ u]
    exact (ho u).mpr hh

-- Exact arbitrary-model unique totality of the literal closed row
-- relation from its verified finite formula membership interface.
-- Destination/action legality remains a separate result.
include P in
theorem literalGlobalPlan3388(ρ:A.Env)(f:DFormula)(w v:Nat)
    (hm:∀η:A.Env,feval E η f↔RowCases3388 A P η)
    (hw:w<3)(hv:v<3)(hwv:ρ 12=num M w)(hvv:ρ 13=num M v)
    (hq:ltP A A.zero (ρ 7))(hsrc:SourceValid3388 A P ρ)
    (hx:ltP A (ρ 11) (affineI3356 A P (1018433,72) (ρ 7))):
    Planned3372 A P ρ (closeFormula3364 f):=by
  obtain ⟨o,ho⟩:=selectedPlan3388 A P ρ w v hq hsrc hx
  refine ⟨o,?_⟩
  intro u
  exact (selectClosed3388 A P (setOut3372 A ρ u) f w v hm hw hv hwv hvv).trans (ho u)

#print axioms openSetOut3388
#print axioms openNoZ3388
#print axioms oldSourceBound3388
#print axioms chooseDest3388
#print axioms bodyPlanned3388
#print axioms bodyNoZ3388
#print axioms selectedPlan3388
#print axioms literalGlobalPlan3388
end ATG.PAResearch.D3388
