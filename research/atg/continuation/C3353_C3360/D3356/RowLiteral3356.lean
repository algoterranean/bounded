import DestDecode3229
import RawTokenD3101
namespace ATG.PAResearch.D3356
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (teval feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- Literal PA terms for the original five-work source code row, with
-- physical big-endian two-bit action fields, not a new code grammar.
def rowT3356(q b r:PATerm):PATerm:=
  .add (.succ q) (.mul r (.add b (nTerm3101 22)))
def actionT3356(q b r j:PATerm):PATerm:=
  .add (rowT3356 q b r) (.add b (.mul (nTerm3101 2) j))

include P in
theorem rowTExact3356(ρ:A.Env)(q b r:PATerm):
    teval E ρ (rowT3356 q b r)=codeRowI M (teval E ρ q) (teval E ρ b) (teval E ρ r):=by
  simp only [rowT3356,Arithmetic.teval,nTermEval3101 A P,codeRowI]
  rw [scEq3005 A P];rfl

include P in
theorem actionTExact3356(ρ:A.Env)(q b r j:PATerm):
    teval E ρ (actionT3356 q b r j)=actionAtI M (teval E ρ q) (teval E ρ b) (teval E ρ r) (teval E ρ j):=by
  simp only [actionT3356,Arithmetic.teval,rowTExact3356 A P,nTermEval3101 A P,actionAtI]
  rfl

def pairD3356(w a v:PATerm):DFormula :=
  dor (dand (eqNum3101 v 0) (dand (.neg (bitD w a)) (.neg (bitD w (.succ a)))))
    (dor (dand (eqNum3101 v 1) (dand (.neg (bitD w a)) (bitD w (.succ a))))
      (dand (eqNum3101 v 2) (dand (bitD w a) (.neg (bitD w (.succ a))))))

include P in
theorem pairDExact3356(ρ:A.Env)(w a v:PATerm):
    feval E ρ (pairD3356 w a v)↔pairAtI M (teval E ρ w) (teval E ρ a) (teval E ρ v):=by
  unfold pairD3356 pairAtI
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,eqNumEval3101 A P]
  change ((teval E ρ v=num M 0∧¬feval E ρ (bitD w a)∧¬feval E ρ (bitD w (.succ a)))∨
    (teval E ρ v=num M 1∧¬feval E ρ (bitD w a)∧feval E ρ (bitD w (.succ a)))∨
    (teval E ρ v=num M 2∧feval E ρ (bitD w a)∧¬feval E ρ (bitD w (.succ a))))↔_
  simp only [bitD_internal E H Q,Arithmetic.teval,scEq3005 A P]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- Free [value,field index,row ordinal,q,b,E]; arbitrary internal indices.
def sourceActionD3356:DFormula:=
  pairD3356 (.var 5) (actionT3356 (.var 3) (.var 4) (.var 2) (.var 1)) (.var 0)

def actionEnv3356(v j r q b w:A.α):A.Env:=
  Arithmetic.push v (Arithmetic.push j (Arithmetic.push r (Arithmetic.push q (Arithmetic.push b (fun _=>w)))))

include P in
theorem sourceActionExact3356(v j r q b w:A.α):
    feval E (actionEnv3356 A v j r q b w) sourceActionD3356 ↔
    pairAtI M w (actionAtI M q b r j) v := by
  unfold sourceActionD3356
  rw [pairDExact3356 A P,actionTExact3356 A P]
  rfl

-- Free [destination,row ordinal,q,b,E,R]. Rank table R is the genuine
-- historical rank witness, not a replacement for the source bit windows.
def sourceDestD3356:DFormula :=
  dand (dle (.var 0) (.succ (.var 2)))
    (dallBelow (.var 3)
      (iff3101
        (bitD (.var 5) (.add (rowT3356 (.var 3) (.var 4) (.var 2)) (.var 0)))
        (bitD (.var 6) (.add (.mul (.var 1) (.var 4)) (.var 0)))))

def destEnv3356(z r q b w R:A.α):A.Env:=
  Arithmetic.push z (Arithmetic.push r (Arithmetic.push q (Arithmetic.push b (Arithmetic.push w (fun _=>R)))))

include P in
theorem sourceDestExact3356(z r q b w R:A.α):
    feval E (destEnv3356 A z r q b w R) sourceDestD3356 ↔
    destRel3229 A P q b w R r z := by
  unfold sourceDestD3356 destRel3229
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dallBelow_eval E H]
  change (leP A z (A.succ q)∧∀j,ltP A j b→feval E (Arithmetic.push j (destEnv3356 A z r q b w R)) (iff3101 _ _))↔_
  apply and_congr Iff.rfl
  have hh(j:A.α):
      feval E (Arithmetic.push j (destEnv3356 A z r q b w R)) (iff3101
        (bitD (.var 5) (.add (rowT3356 (.var 3) (.var 4) (.var 2)) (.var 0)))
        (bitD (.var 6) (.add (.mul (.var 1) (.var 4)) (.var 0))))↔
      ((M).bit (A.add (codeRowI M q b r) j) w↔rankBit3229 A P R b z j) := by
    unfold iff3101
    rw [Arithmetic.dand_eval]
    change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧
      (feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
    rw [bitD_internal E H Q,bitD_internal E H Q]
    simp only [Arithmetic.teval,rowTExact3356 A P,rankBit3229]
    change (((M).bit (A.add (codeRowI M q b r) j) w→(M).bit (A.add (A.mul z b) j) R)∧
      ((M).bit (A.add (A.mul z b) j) R→(M).bit (A.add (codeRowI M q b r) j) w))↔_
    tauto
  exact ⟨fun h j hj=>(hh j).mp (h j hj),fun h j hj=>(hh j).mpr (h j hj)⟩

-- Actual literal source decoder: valid historical static code entails
-- the destination and every one of eleven action values exist UNIQUE,
-- with no assumed external evaluation function on nonstandard codes.
include P in
theorem literalSourceRowTotal3356(q b w R r:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then w else R) (staticFormula .decision))
    (hr:ltP A r (A.mul q (num M 972))):
    (∃z,feval E (destEnv3356 A z r q b w R) sourceDestD3356∧
       ∀z',feval E (destEnv3356 A z' r q b w R) sourceDestD3356→z'=z)∧
    ∀j,ltP A j (num M 11)→
      ∃v,leP A v (num M 2)∧feval E (actionEnv3356 A v j r q b w) sourceActionD3356∧
      ∀v',feval E (actionEnv3356 A v' j r q b w) sourceActionD3356→v'=v := by
  have hd:=actualCodeDecode3229 A P q b w R r h hr
  constructor
  · obtain ⟨z,hz,hu⟩:=hd.1
    exact ⟨z,(sourceDestExact3356 A P z r q b w R).mpr hz,
      fun z' hz'=>hu z' ((sourceDestExact3356 A P z' r q b w R).mp hz')⟩
  · intro j hj
    obtain ⟨v,hv,ha,hu⟩:=hd.2 j hj
    exact ⟨v,hv,(sourceActionExact3356 A P v j r q b w).mpr ha,
      fun v' hv'=>hu v' ((sourceActionExact3356 A P v' j r q b w).mp hv')⟩

#print axioms rowTExact3356
#print axioms actionTExact3356
#print axioms pairDExact3356
#print axioms sourceActionExact3356
#print axioms sourceDestExact3356
#print axioms literalSourceRowTotal3356
end ATG.PAResearch.D3356
