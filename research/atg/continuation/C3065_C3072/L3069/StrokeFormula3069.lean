import TokenRead3037
import PieceFormula3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Token-stroke row parameters [n,x,B,QB,HB,stride,input0,work0,s0,s1,s2,rank].
-- In inner env [j,off,k,n,x,B,QB,HB,stride,input0,work0,s0,s1,s2,rank],
-- j is stroke counter, k is local physical row =3*j+phase.
def strokeEnv3069(n x B QB HB stride h0 p0 s0 s1 s2 rank:A.α):A.Env:=
  Arithmetic.push n (Arithmetic.push x (Arithmetic.push B (Arithmetic.push QB
    (Arithmetic.push HB (Arithmetic.push stride (Arithmetic.push h0 (Arithmetic.push p0
    (Arithmetic.push s0 (Arithmetic.push s1 (Arithmetic.push s2 (fun _=>rank)))))))))))

def strokeCtrlMap3069(sidx:Nat):TS
  | 0=>.var 1
  | 1=>.add (.var 10) (.var 0)
  | 2=>.var 3
  | 3=>.var 4
  | 4=>.var 5
  | 5=>.var 6
  | 6=>.var 7
  | 7=>.var 8
  | 8=>.add (.var 9) (.var 2)
  | _=>.var sidx

def strokeTapeMap3069:TS
  | 0=>.var 1
  | 1=>.zero
  | 2=>.var 3
  | 3=>.var 4
  | 4=>.var 5
  | _=>.zero

def threeTerm3069:PATerm:=.succ (.succ (.succ .zero))
def phaseD3069(r:PATerm)(sidx:Nat):DFormula:=
  dand (.eq (.var 2) (.add (.mul threeTerm3069 (.var 0)) r))
    (dor (substF (strokeCtrlMap3069 sidx) freeControlD3013) (substF strokeTapeMap3069 tapeLocalD2965))

def strokeD3069:DFormula:=
  .ex (dor (phaseD3069 .zero 11)
    (dor (phaseD3069 (.succ .zero) 12) (phaseD3069 (.succ (.succ .zero)) 13)))

include P in
theorem strokePhaseEval3069(n x B QB HB stride h0 p0 s0 s1 s2 rank j k off:A.α)
    (r:PATerm)(v s:A.α)(sidx:Nat)
    (hs:(strokeEnv3069 A n x B QB HB stride h0 p0 s0 s1 s2 rank) (sidx-3)=s)
    (hsidx:3≤sidx)
    (hr:Arithmetic.teval E (Arithmetic.push j (Arithmetic.push off (Arithmetic.push k
      (strokeEnv3069 A n x B QB HB stride h0 p0 s0 s1 s2 rank)))) r=v):
    feval E (Arithmetic.push j (Arithmetic.push off (Arithmetic.push k
      (strokeEnv3069 A n x B QB HB stride h0 p0 s0 s1 s2 rank)))) (phaseD3069 r sidx)↔
      k=A.add (A.mul (num M 3) j) v∧
        frameSpec3021 A P n x B QB HB stride (A.add h0 k) s (A.add p0 j) A.zero off:=by
  let ξ:=Arithmetic.push j (Arithmetic.push off (Arithmetic.push k
      (strokeEnv3069 A n x B QB HB stride h0 p0 s0 s1 s2 rank)))
  have hsidx':ξ sidx=s:=by
    obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hsidx
    subst sidx
    simp only [Nat.add_sub_cancel_left] at hs
    rw [Nat.add_comm 3 d]
    exact hs
  have hm:Arithmetic.envT E ξ (strokeCtrlMap3069 sidx)=
      Arithmetic.push off (Arithmetic.push (A.add p0 j) (carryParams2965 A n x B
        (controlsEnv2973 A QB HB stride (A.add h0 k) s))):=by
    funext i
    rcases i with _|_|_|_|_|_|_|_|_|i <;> first | rfl | exact hsidx'
  have ht:Arithmetic.envT E ξ strokeTapeMap3069=
      Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n x B (fun _=>A.zero))):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  change feval E ξ (phaseD3069 r sidx)↔_
  unfold phaseD3069
  rw [Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,hm,ht]
  have he:feval E ξ (.eq (.var 2) (.add (.mul threeTerm3069 (.var 0)) r))↔k=A.add (A.mul (num M 3) j) v:=by
    have h3:num M 3=A.succ (A.succ (A.succ A.zero)):=by rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [h3,←hr];rfl
  exact and_congr he (or_congr
    (freeControlExact3013 A P n x B QB HB stride (A.add h0 k) s (A.add p0 j) off)
    (tapeLocalExact2965 A P n x B A.zero off (fun _=>A.zero)))

include P in
theorem strokeExact3069(n x B QB HB stride h0 p0 s0 s1 s2 rank k off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push k (strokeEnv3069 A n x B QB HB stride h0 p0 s0 s1 s2 rank))) strokeD3069↔
      ∃j,(k=A.add (A.mul (num M 3) j) A.zero∧frameSpec3021 A P n x B QB HB stride (A.add h0 k) s0 (A.add p0 j) A.zero off)∨
        (k=A.add (A.mul (num M 3) j) (oneA A)∧frameSpec3021 A P n x B QB HB stride (A.add h0 k) s1 (A.add p0 j) A.zero off)∨
        (k=A.add (A.mul (num M 3) j) (num M 2)∧frameSpec3021 A P n x B QB HB stride (A.add h0 k) s2 (A.add p0 j) A.zero off):=by
  unfold strokeD3069
  change (∃j,feval E _ (dor _ _))↔_
  apply exists_congr
  intro j
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval]
  exact or_congr
    (strokePhaseEval3069 A P n x B QB HB stride h0 p0 s0 s1 s2 rank j k off .zero A.zero s0 11 rfl (by decide) rfl)
    (or_congr
      (strokePhaseEval3069 A P n x B QB HB stride h0 p0 s0 s1 s2 rank j k off (.succ .zero) (oneA A) s1 12 rfl (by decide) rfl)
      (strokePhaseEval3069 A P n x B QB HB stride h0 p0 s0 s1 s2 rank j k off (.succ (.succ .zero)) (num M 2) s2 13 rfl (by decide) (by rw [numTwo2965 A P];rfl)))

def strokeRankD3069:DFormula:=bitD (.var 13) (.var 0)
include P in
theorem strokeRankExact3069(a start n x B QB HB stride h0 p0 s0 s1 s2 rank:A.α):
    feval E (Arithmetic.push a (Arithmetic.push start (strokeEnv3069 A n x B QB HB stride h0 p0 s0 s1 s2 rank)))
      strokeRankD3069↔(M).bit a rank:=by
  unfold strokeRankD3069
  rw [bitD_internal E H Q]
  rfl

#print axioms strokePhaseEval3069
#print axioms strokeExact3069
#print axioms strokeRankExact3069
end ATG.PAResearch.L2781
