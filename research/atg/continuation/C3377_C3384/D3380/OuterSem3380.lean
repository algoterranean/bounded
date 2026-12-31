import CaseDecode3380
namespace ATG.PAResearch.D3380
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364
open Arithmetic (teval feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

include P in
theorem arrivalCaseSem3380(ρ:A.Env)(mv w v:Nat):
    feval E ρ (arrivalRowCase3364 mv w v)↔
    ρ 13=teval E ρ (arrT mv pT)∧ltP A (ρ 7) (A.succ (A.succ (ρ 8)))∧
    ρ 14=num M w∧ρ 15=num M v∧feval E ρ (arrivalD3364 mv w v):=by
  unfold arrivalRowCase3364
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,
      Arithmetic.dand_eval,scanSemExact3380 A P]
  change (ρ 13=teval E ρ (arrT mv pT)∧ltP A (ρ 7) (A.succ (A.succ (ρ 8)))∧
    (ρ 14=num M w∧ρ 15=num M v)∧_)↔_
  simp only [and_assoc]

include P in
theorem cleanupCaseSem3380(ρ:A.Env)(phase side sign w v:Nat):
    feval E ρ (cleanupRowCase3364 phase side sign w v)↔
    ρ 13=teval E ρ (if phase<2 then clearT phase side sign else qrewT sign)∧ρ 7=A.zero∧
    ρ 14=num M w∧ρ 15=num M v∧feval E ρ (cleanupD3364 phase side sign w v):=by
  unfold cleanupRowCase3364
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,eqNumEval3101 A P,
      Arithmetic.dand_eval,scanSemExact3380 A P]
  change (ρ 13=teval E ρ (if phase<2 then clearT phase side sign else qrewT sign)∧ρ 7=A.zero∧
    (ρ 14=num M w∧ρ 15=num M v)∧_)↔_
  simp only [and_assoc]

include P in
theorem arrivalOffsetExact3380(ρ:A.Env)(mv:Nat):
    teval E ρ (arrT mv pT)=A.add (affineI3356 A P (1018431+mv/2,54+2*(mv/2)) (ρ 8)) (ρ 7):=by
  unfold arrT pT
  simp only [Arithmetic.teval,affineTExact3356 A P];rfl

include P in
theorem affineConst3380(q:A.α)(p:Aff3356)(n:Nat):
    affineI3356 A P (p.1,p.2+n) q=A.add (affineI3356 A P p q) (num M n):=by
  unfold affineI3356
  rw [numAdd2973 A P,add_assoc A C]

include P in
theorem clearOffsetExact3380(ρ:A.Env)(phase side sg:Nat):
    teval E ρ (clearT phase side sg)=
      A.add (affineI3356 A P (1018433,58+6*phase) (ρ 8)) (num M (2*side+sg)):=by
  unfold clearT qT
  rw [affineTExact3356 A P]
  change affineI3356 A P (1018433,58+6*phase+2*side+sg) (ρ 8)=_
  rw [Nat.add_assoc (58+6*phase) (2*side) sg]
  exact affineConst3380 A P (ρ 8) (1018433,58+6*phase) (2*side+sg)

include P in
theorem qrewOffsetExact3380(ρ:A.Env)(sg:Nat):
    teval E ρ (qrewT sg)=A.add (affineI3356 A P (1018433,70) (ρ 8)) (num M sg):=by
  unfold qrewT qT
  rw [affineTExact3356 A P]
  exact affineConst3380 A P (ρ 8) (1018433,70) sg

include P in
theorem arrivalSizeExact3380(q:A.α):
    affineI3356 A P (1,2) q=A.succ (A.succ q):=by
  unfold affineI3356
  rw [show num M 1=oneA A from zero_add A C _,one_mul A C,
      numSucc2973 A P 1,numSucc2973 A P 0]
  change A.add q (A.succ (A.succ A.zero))=_
  rw [(C).addS,(C).addS,(C).add0]

#print axioms arrivalCaseSem3380
#print axioms cleanupCaseSem3380
#print axioms arrivalOffsetExact3380
#print axioms affineConst3380
#print axioms clearOffsetExact3380
#print axioms qrewOffsetExact3380
#print axioms arrivalSizeExact3380
end ATG.PAResearch.D3380
