import TargetBound3385
namespace ATG.PAResearch.D3388
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.A3385
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "Q" q => affineI3356 A P (1018433,72) q

def DestLegal3388(ρ:A.Env)(f:DFormula):Prop:=
  feval E ρ f→leP A (ρ 0) (A.succ (Q (ρ 8)))

include P in
theorem leafDest3388(ρ:A.Env)(d:PATerm)(w v m0 m1:Nat)
    (hd:leP A (teval E ρ d) (A.succ (Q (ρ 8)))):
    DestLegal3388 A P ρ (outD3364 d w v m0 m1):=by
  intro h
  have he:=(outExact3364 A P ρ d w v m0 m1).mp h
  rw [he.1];exact hd

include P in
theorem branchDest3388(ρ:A.Env)(j:Nat)(f:Nat→DFormula)
    (h:∀a,a<3→DestLegal3388 A P ρ (f a)):
    DestLegal3388 A P ρ (branchAction j f):=by
  intro hf
  obtain ⟨a,ha,_,hh⟩:=(branchActionExact3364 A P ρ j f).mp hf
  exact h a ha hh

include P in
theorem stBoundNat3388(ρ:A.Env)(side phase slot:Nat)(hs:side<3)(hi:phase<27)
    (hslot:slot<slotCount3364 phase)
    (hp:if phase==0 || phase==6 then ρ 7=A.zero
       else if phase<14 then ltP A (ρ 7) (ρ 8) else ltP A (ρ 7) (A.mul (num M 972) (ρ 8))):
    leP A (teval E ρ (st side phase (slotRad3364 phase) slot)) (A.succ (Q (ρ 8))):=by
  have h:=stBound A P ρ ⟨side,hs⟩ ⟨phase,hi⟩ slot ⟨hslot,hp⟩
  exact lt_le A _ _ (lt_trans A C _ _ _ h (lt_self_succ A C _))

include P in
theorem zeroBoundary3388(ρ:A.Env)(side:Nat)(hs:side<3)(hp:ρ 7=A.zero)
    (hq:ltP A A.zero (ρ 8)):
    leP A (teval E ρ (st side 1 0 0)) (A.succ (Q (ρ 8))):=by
  have hb:=stBoundNat3388 A P ρ side 1 0 hs (by decide) (by decide) (by simpa [hp] using hq)
  have he:teval E ρ (st side 1 0 0)=teval E ρ (st side 1 1 0):=by
    rw [stExact3380 A P,stExact3380 A P,hp]
    rw [(C).mul0,(C).mul0]
  rw [he];exact hb

theorem readTrackBound3388(s:Nat):(readSlot3364 s).1<5:=by
  unfold readSlot3364
  split_ifs <;> simp

theorem readUpdateBound3388(s z:Nat)(hs:s<121)(hz:z<3):
    let (i,t):=readSlot3364 s
    if i<4 then (3^(i+1)-1)/2+3*t+z<121 else 3*t+z<243:=by
  unfold readSlot3364
  split_ifs <;> simp <;> omega


#print axioms leafDest3388
#print axioms branchDest3388
#print axioms stBoundNat3388
#print axioms zeroBoundary3388
#print axioms readTrackBound3388
#print axioms readUpdateBound3388
end ATG.PAResearch.D3388
