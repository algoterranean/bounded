import InitRows3444
import VirtualPA3444
import ReadScan3237
namespace ATG.PAResearch.D3444
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3388
open ATG.PAResearch.A3369 ATG.PAResearch.A3377
open Arithmetic (feval teval)
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

def accFive3444(w0 w1 w2 w3 w4:Nat):Nat:=81*w0+27*w1+9*w2+3*w3+w4
include P in
theorem scanFiveExact3444(s:A.α)(a w0 w1 w2 w3 w4:Nat):
    scanRowI M s (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)=
    A.add (A.mul (num M 972) s) (num M (243*a+accFive3444 w0 w1 w2 w3 w4)):=by
  unfold scanRowI
  change A.add (A.mul s (num M 972))
    (A.add (A.mul (num M 3)
      (A.add (A.mul (num M 3)
        (A.add (A.mul (num M 3)
          (A.add (A.mul (num M 3)
            (A.add (A.mul (num M 3) (num M a)) (num M w0))) (num M w1))) (num M w2))) (num M w3))) (num M w4))=_
  rw [mul_comm A C s (num M 972)]
  repeat first | rw [←numMul2981 A P] | rw [←numAdd2973 A P]
  congr 2
  unfold accFive3444;omega

noncomputable def chooseOut3444(q s:A.α)(side slot w v:Nat):RowVals A:=
  ⟨phaseOrdinal3444 A P q (A.add (A.mul (num M 972) s) (num M (243*virtual side v+slot))) side 14 0,
    num M w,num M v,num M 1,num M 1,num M 1,A.zero⟩

-- The real choose phase freezes all five scanned trits in ordered
-- accumulator slot. It selects the old native row for the actual
-- virtual input symbol (not the outer input symbol).
include P in
theorem chooseCoreRow3444(ρ:A.Env)(s:A.α)(side:Fin 3)(slot w v:Nat)
    (hs:ltP A s (ρ 2))(hl:slot<243)(hw:w<3)(hv:v<3)(hg:goodSide side.val v=true):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val 5 slot) (num M w) (num M v)
      (chooseOut3444 A P (ρ 2) s side.val slot w v):=by
  let x:=phaseOrdinal3444 A P (ρ 2) s side.val 5 slot
  let c:=chooseOut3444 A P (ρ 2) s side.val slot w v
  let η:=openEnv3380 A (coreEnv3444 A P ρ x w v c) s A.zero
  apply coreCase3444 A P ρ x w v c (.old side 5 slot s) A.zero hw hv
  · exact oldOrdinalExact3444 A P (ρ 2) s side 5 slot ⟨hl,hs⟩
  · trivial
  · change feval E η (oldDispatch3364 side.val 5 slot w v)
    have hd:oldDispatch3364 side.val 5 slot w v=outD3364 (indexT3364 side.val 14 qT (.mul (coeffT3356 5) (scale3364 972 (243*virtual side.val v+slot) pT))) w v 1 1:=by
      unfold oldDispatch3364
      simp [hg,Id.run,pure,Bind.bind]
    rw [hd,outExact3364 A P]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change c.d=teval E η (indexT3364 side.val 14 qT (.mul (coeffT3356 5) (scale3364 972 (243*virtual side.val v+slot) pT)))
    unfold c chooseOut3444 phaseOrdinal3444 indexT3364 scale3364
    simp only [Arithmetic.teval,affineTExact3356 A P,coeffTExact3356 A P]
    change A.add (affineI3356 A P (addAff3356 (339477*side.val,18*side.val) (oldOff3364 14)) (ρ 2))
      (A.add (A.mul (num M 5) (A.add (A.mul (num M 972) s) (num M (243*virtual side.val v+slot)))) A.zero)=_
    rw [(C).add0]
    rfl

include P in
theorem chooseFiveRow3444(ρ:A.Env)(s:A.α)(side:Fin 3)(w v w0 w1 w2 w3 w4:Nat)
    (hs:ltP A s (ρ 2))(hw:w<3)(hv:v<3)(hg:goodSide side.val v=true)
    (h0:w0<3)(h1:w1<3)(h2:w2<3)(h3:w3<3)(h4:w4<3):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val 5 (accFive3444 w0 w1 w2 w3 w4))
       (num M w) (num M v)
      ⟨phaseOrdinal3444 A P (ρ 2) (scanRowI M s (num M (virtual side.val v)) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)) side.val 14 0,
        num M w,num M v,num M 1,num M 1,num M 1,A.zero⟩:=by
  have hacc:accFive3444 w0 w1 w2 w3 w4<243:=by unfold accFive3444;omega
  rw [scanFiveExact3444 A P]
  exact chooseCoreRow3444 A P ρ s side _ w v hs hacc hw hv hg
#print axioms scanFiveExact3444
#print axioms chooseCoreRow3444
#print axioms chooseFiveRow3444
end ATG.PAResearch.D3444
