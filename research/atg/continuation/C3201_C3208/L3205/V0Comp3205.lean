import Payload3205
import Length3205
import V0Syntax
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549
open ATG.TwoSorted
open Arithmetic (feval push)
set_option maxHeartbeats 6000000
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C
local notation "M" => actual_PA_words A P

def combinedEnv3205(n s:Nat→A.α):A.Env:=fun i=>if i%2=0 then n (i/2) else s (i/2)
def compN3205:TS
  | 0=>.var 0
  | i+1=>.var (2*i+1)
def compS3205:TS:=fun i=>.var (2*i+2)
include P in
theorem actualV0Comp3205:V0.Comprehension M:=by
  intro p n s bound
  let ρ:=combinedEnv3205 A n s
  obtain ⟨w,hw,hbits⟩:=actual_payload_comprehension A P (boundedD compN3205 compS3205 p) bound ρ
  refine ⟨w,divZeroLength3205 A P w bound hw,?_⟩
  intro j hj
  have hj':ltP A j bound:=((le_lt_or_eq A C _ _).mp hj.1).resolve_right hj.2
  refine (hbits j hj').trans ?_
  have hn:Arithmetic.envT E (Arithmetic.push j ρ) compN3205=ATG.TwoSorted.push j n:=by
    funext k;cases k with
    | zero=>rfl
    | succ k=>
      change ρ (2*k)=n k
      dsimp [ρ,combinedEnv3205]
      have hm:(2*k)%2=0:=by omega
      have hd:(2*k)/2=k:=by omega
      rw [hm,hd,if_pos rfl]
  have hs:Arithmetic.envT E (Arithmetic.push j ρ) compS3205=s:=by
    funext k
    change ρ (2*k+1)=s k
    dsimp [ρ,combinedEnv3205]
    have hm:(2*k+1)%2=1:=by omega
    have hd:(2*k+1)/2=k:=by omega
    rw [hm,hd,if_neg (by decide)]
  have h:=boundedD_model E H Q (actualWordGraphs E H B I Q L) p compN3205 compS3205 (Arithmetic.push j ρ)
  rw [hn,hs] at h
  exact h
#print axioms actualV0Comp3205
end ATG.PAResearch.L3205
