import ChooseStep3492
namespace ATG.PAResearch.D3492
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C
def writePhase3492(low:Bool):Fin 27:=if low then 19 else 18
def writeNext3492(low:Bool):Fin 27:=if low then 20 else 19
def writeDigit3492(low:Bool)(z:Nat):Nat:=if low then z%2 else z/2

-- Actual selected source action bits determine each physical write,
-- at the genuine phase18/19 row with original row provenance rid.
include P in
theorem writeCore3492(rid:A.α)(low:Bool)(track w z:Nat)(hrid:ltP A rid (A.mul (num M 972) D.q))
    (hj:track<5)(hw:w<3)(hz:z<3)
    (hAction:pairAtI M D.E (actionAtI M D.q D.b rid (num M track)) (num M z)):
    CoreRel A P (wrapParams A P D.q D.b D.E D.R)
      (phaseOrdinal3444 A P D.q rid D.side.val (writePhase3492 low).val track) (num M w) (num M D.v)
      (phaseOut3460 A P D.q rid D.side.val (writeNext3492 low).val track (writeDigit3492 low z) D.v 2):=by
  let ρ:=wrapParams A P D.q D.b D.E D.R
  let x:=phaseOrdinal3444 A P D.q rid D.side.val (writePhase3492 low).val track
  let c:=phaseOut3460 A P D.q rid D.side.val (writeNext3492 low).val track (writeDigit3492 low z) D.v 2
  have hs:validShape3380 A P D.q (.old D.side (writePhase3492 low) track rid):=by cases low <;> exact ⟨hj,hrid⟩
  apply coreCase3444 A P ρ x w D.v c (.old D.side (writePhase3492 low) track rid) A.zero hw D.hv
  · exact oldOrdinalExact3444 A P D.q rid D.side (writePhase3492 low) track hs
  · cases low <;> trivial
  · let η:=openEnv3380 A (coreEnv3444 A P ρ x w D.v c) rid A.zero
    change feval X η (oldDispatch3364 D.side.val (writePhase3492 low).val track w D.v)
    have hd:oldDispatch3364 D.side.val (writePhase3492 low).val track w D.v=
        branchAction track (fun a=>outD3364 (st D.side.val (writeNext3492 low).val (slotRad3364 (writeNext3492 low).val) track) (writeDigit3492 low a) D.v 2 1):=by
      cases low <;> simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364,writePhase3492,writeNext3492,writeDigit3492]
    rw [hd,branchActionExact3364 A P]
    refine ⟨z,hz,hAction,?_⟩
    exact phaseOutExact3460 A P ρ D.q rid x D.side.val (writeNext3492 low).val track w D.v (writeDigit3492 low z) 2 rfl

-- Actual physical frame after choose uses source row provenance rid
-- rather than source state. V can be patched during writes.
def writeFrame3492(rid time:A.α)(phase:Fin 27)(slot:Nat)(p:A.α)(V:A.α→A.α→A.α):Prop:=
  SFrame A P (scanQ3484 A P D) (scanB3484 A P D) D.n D.T time
    (coreOrdinal3468 A P D.q rid D.side.val phase.val slot) D.ip D.W (cursorHeads3468 A p D.h) V∧
  (M).bit (sOutLen M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T time D.k) D.W∧
  ∀j,ltP A j D.k→((M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T D.base j) D.W↔
    (M).bit (sOutBit M (scanQ3484 A P D) (scanB3484 A P D) D.n D.T time j) D.W)

-- Actual phase18/19 write: exactly one scratch trit changed to the
-- specified source-write digit, scratch head right, query unchanged.
include P in
theorem actualWriteDigit3492(rid time p:A.α)(low:Bool)(track w z:Nat)(V:A.α→A.α→A.α)
    (hrid:ltP A rid (A.mul (num M 972) D.q))(hj:track<5)(hw:w<3)(hz:z<3)(ht:ltP A time D.T)
    (hAction:pairAtI M D.E (actionAtI M D.q D.b rid (num M track)) (num M z))
    (hf:writeFrame3492 A P D rid time (writePhase3492 low) track p V)
    (hW:V (num M 0) p=num M w)(hV:V (num M 1) D.h=num M D.v):
    writeFrame3492 A P D rid (sc M time) (writeNext3492 low) track (A.succ p)
      (patchScratch3468 A V p (num M (writeDigit3492 low z))):=by
  let x:=phaseOrdinal3444 A P D.q rid D.side.val (writePhase3492 low).val track
  let c:=phaseOut3460 A P D.q rid D.side.val (writeNext3492 low).val track (writeDigit3492 low z) D.v 2
  let U:=patchScratch3468 A V p (num M (writeDigit3492 low z))
  have hc:=writeCore3492 A P D rid low track w z hrid hj hw hz hAction
  have hx:=phaseLive3468 A P D.q rid D.side (writePhase3492 low) track (by cases low <;> exact ⟨hj,hrid⟩)
  have hd:=phaseLive3468 A P D.q rid D.side (writeNext3492 low) track (by cases low <;> exact ⟨hj,hrid⟩)
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hSc0:V (num M 0) (cursorHeads3468 A p D.h (num M 0))=num M w:=by simpa [cursorHeads3468,show num M 0=A.zero by rfl] using hW
  have hSc1:V (num M 1) (cursorHeads3468 A p D.h (num M 1))=num M D.v:=by simpa [cursorHeads3468,hn] using hV
  have hm:∀j,ltP A j (num M 2)→moveI M (cursorHeads3468 A p D.h j) (cursorHeads3468 A (A.succ p) D.h j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynMv,if_true,c,phaseOut3460]
      exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
    · simp only [cursorHeads3468,dynMv,hn,if_false,c,phaseOut3460]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j a,ltP A j (num M 2)→leP A a D.T→
    (a=cursorHeads3468 A p D.h j→U j a=dynWr A c j)∧
    (a≠cursorHeads3468 A p D.h j→U j a=V j a):=by
    intro j a hj ha
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [cursorHeads3468,dynWr,U,patchScratch3468,c,phaseOut3460,if_true,true_and]
      exact ⟨fun he=>if_pos he,fun he=>if_neg he⟩
    · simp only [cursorHeads3468,dynWr,U,patchScratch3468,hn,if_false,false_and,c,phaseOut3460]
      refine ⟨?_,fun _=>trivial⟩;intro he;rw [he];exact hV
  obtain ⟨hn,ho,hbits⟩:=silentCoreStep3452 A P D.q D.b D.E D.R D.n D.T time D.e D.W D.F D.ip D.k x
    (num M D.a) (num M w) (num M D.v) c (cursorHeads3468 A p D.h) (cursorHeads3468 A (A.succ p) D.h) V U
    D.ctx ht hx hd (numeralLt A P D.a 4 D.ha) (numeralLt A P w 3 hw) (numeralLt A P D.v 3 D.hv)
    hc rfl rfl hf.1 D.hIp D.hInput hSc0 hSc1 hm hNew D.hk hf.2.1
  exact ⟨hn,ho,fun j hj=>(hf.2.2 j hj).trans (hbits j hj)⟩
#print axioms writeCore3492
#print axioms actualWriteDigit3492
end ATG.PAResearch.D3492
