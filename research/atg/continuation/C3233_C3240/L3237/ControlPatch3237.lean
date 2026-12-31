import RowPatch3237
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Free [off,i,state,input,q+2,headBase,parameters]. Actual state and
-- input one-hot fields; arbitrary supplied literal body only after headBase.
def controls3237(g:DFormula):DFormula:=
  dor (.eq (.var 0) (.var 2))
      (dor (.eq (.var 0) (.add (.var 4) (.var 3)))
        (dand (dle (.var 5) (.var 0))
         (substF (fun j=>if j=0 then .var 0 else if j=1 then .var 1 else .var (j+4)) g)))
def ctrlParams3237(s h qs hb:A.α)(ρ:A.Env):A.Env:=
  Arithmetic.push s (Arithmetic.push h (Arithmetic.push qs (Arithmetic.push hb ρ)))
include P in
theorem controlsExact3237(g:DFormula)(off i s h qs hb:A.α)(ρ:A.Env):
    feval E (Arithmetic.push off (Arithmetic.push i (ctrlParams3237 A s h qs hb ρ))) (controls3237 g)↔
      off=s∨off=A.add qs h∨
        (leP A hb off∧feval E (Arithmetic.push off (Arithmetic.push i ρ)) g):=by
  unfold controls3237
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push off (Arithmetic.push i (ctrlParams3237 A s h qs hb ρ)))
      (fun j=>if j=0 then .var 0 else if j=1 then .var 1 else .var (j+4))=
      Arithmetic.push off (Arithmetic.push i ρ):=by funext j;rcases j with _|_|j<;>rfl
  rw [he]
  rfl
include P in
theorem packedControlPatch3237(g:DFormula)(q b n T W i s h:A.α)(ρ:A.Env)
    (hi:leP A i T)(hs:leP A s (sc M q))(hh:leP A h (sc M n)):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))∧
      (∀j,leP A j (sc M q)→((M).bit (stateAtI M q b n T i j) V↔j=s))∧
      (∀j,leP A j (sc M n)→((M).bit (inputAtI M q b n T i j) V↔j=h)):=by
  let qs:=A.add q (num M 2)
  let hb:=A.add qs (A.add n (num M 2))
  obtain ⟨V,hV,hRank,hRows⟩:=patchWholeRow3237 A P (controls3237 g) (rankSize2965 A P q b)
    (width2965 A P q n T) (A.succ T) i W (ctrlParams3237 A s h qs hb ρ)
  have hi':ltP A i (A.succ T):=(lt_succ_le A C _ _).mpr hi
  have hqs:qs=A.succ (sc M q):=by
    unfold qs;rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _,(C).addS]
    rfl
  have hns:A.add n (num M 2)=A.succ (sc M n):=by
    rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _,(C).addS];rfl
  have hsw:ltP A s qs:=hqs.symm ▸ (lt_succ_le A C _ _).mpr hs
  have hhw:ltP A h (A.add n (num M 2)):=hns.symm ▸ (lt_succ_le A C _ _).mpr hh
  have hbW:leP A hb (width2965 A P q n T):=by
    rw [widthExact2965 A P]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  have hqh:leP A qs hb:=add_ge_left A _ _
  refine ⟨V,hV,hRank,?_,?_⟩
  · intro j hj
    have hjq:ltP A j qs:=hqs.symm ▸ (lt_succ_le A C _ _).mpr hj
    have hjw:ltP A j (width2965 A P q n T):=lt_le_trans A C _ _ _ hjq (le_trans A C _ _ _ hqh hbW)
    change ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i j) V↔j=s)
    rw [hRows i j hi' hjw,controlsExact3237 A P]
    simp only [true_and,false_and,or_false,not_true]
    have hno:j≠A.add qs h:=fun he=>lt_not_le A C _ _ hjq (he.symm ▸ add_ge_left A qs h)
    have hno':¬leP A hb j:=fun hle=>lt_not_le A C _ _ hjq (le_trans A C _ _ _ hqh hle)
    simp [hno,hno']
  · intro j hj
    have hjn:ltP A j (A.add n (num M 2)):=hns.symm ▸ (lt_succ_le A C _ _).mpr hj
    have hjb:ltP A (A.add qs j) hb:=add_lt_mono_left A C _ _ _ hjn
    have hjw:ltP A (A.add qs j) (width2965 A P q n T):=lt_le_trans A C _ _ _ hjb hbW
    change ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i (A.add qs j)) V↔j=h)
    rw [hRows i _ hi' hjw,controlsExact3237 A P]
    simp only [true_and,false_and,or_false,not_true]
    have hno:A.add qs j≠s:=fun he=>lt_not_le A C _ _ hsw (he ▸ add_ge_left A qs j)
    have hno':¬leP A hb (A.add qs j):=fun hle=>lt_not_le A C _ _ hjb hle
    simp [hno,hno']
    exact ⟨fun he=>add_cancel_left A C _ _ _ he,fun he=>congrArg (A.add qs) he⟩
#print axioms controlsExact3237
#print axioms packedControlPatch3237
end ATG.PAResearch.L3237
