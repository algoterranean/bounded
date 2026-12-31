import StageSyntax3596
namespace ATG.PAResearch.D3596
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open Arithmetic (beta)

-- Arithmetic side: a positive base makes every next quotient no larger.
include P in
theorem quotientNoninc3596(x m y r:A.α)(hm:leP A (num M 2) m)(h:DivRel A x m y r):
 leP A y x:=by
 have hOne:leP A (num M 1) m:=le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) hm
 have hh:=mul_mono_left A C _ _ y hOne
 rw [mul_comm A C y (num M 1),mul_comm A C y m,show num M 1=oneA A from zero_add A C _,one_mul A C] at hh
 exact le_trans A C _ _ _ hh (div_bound A C x m y r h).1
def quotBoundD3596:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0)) (dle (.var 0) (.var 5))))
def quotBoundEnv3596(h a b x:A.α):A.Env:=fun i=>match i with |0=>h|1=>a|2=>b|_=>x
include P in
theorem quotBoundExact3596(j h a b x:A.α):
 feval E (Arithmetic.push j (quotBoundEnv3596 A h a b x)) quotBoundD3596↔
 (leP A j h→leP A (beta E a b j) x):=by
 unfold quotBoundD3596
 change (feval E _ (dle _ _)→∃y:A.α,feval E _ (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 constructor
 · rintro ⟨y,hy⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hy
   change y=beta E a b j∧leP A y x at hy
   rw [←hy.1];exact hy.2
 · intro hy
   refine ⟨beta E a b j,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
   exact ⟨rfl,hy⟩
include P in
theorem allQuotBound3596(h a b x m:A.α)(hm:leP A (num M 2) m)
 (h0:beta E a b A.zero=x)
 (hHist:∀j,ltP A j h→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r):
 ∀j,leP A j h→leP A (beta E a b j) x:=by
 let ρ:=quotBoundEnv3596 A h a b x
 have hb:feval E (Arithmetic.push A.zero ρ) quotBoundD3596:=by
   apply (quotBoundExact3596 A P _ _ _ _ _).mpr
   intro _;rw [h0];exact le_refl A C _
 have hs(j:A.α)(hj:feval E (Arithmetic.push j ρ) quotBoundD3596):
    feval E (Arithmetic.push (A.succ j) ρ) quotBoundD3596:=by
   apply (quotBoundExact3596 A P _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A j h:=(succ_le_lt A C _ _).mp hle
   obtain ⟨r,hr⟩:=hHist j hlt
   exact le_trans A C _ _ _ (quotientNoninc3596 A P _ _ _ _ hm hr)
     ((quotBoundExact3596 A P _ _ _ _ _).mp hj (lt_le A _ _ hlt))
 intro j hj
 exact (quotBoundExact3596 A P _ _ _ _ _).mp (expanded_induction A C quotBoundD3596 ρ hb hs j) hj
include P in
theorem allStageTimeBound3596(h a b c d x m start T:A.α)(hm:leP A (num M 2) m)
 (h0:beta E a b A.zero=x)(ht0:beta E c d A.zero=A.zero)
 (hHist:∀j,ltP A j h→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r∧
   beta E c d (A.succ j)=A.add (beta E c d j) (roundCost3532 A P (beta E a b j) (beta E a b (A.succ j))))
 (hTime:leP A (A.add start (A.add (A.mul (num M 9) x) (A.mul (num M 5) h))) T):
 ∀j,leP A j h→leP A (A.add start (beta E c d j)) T:=by
 intro j hj
 have hh:=ATG.PAResearch.ROOT3535.cumulativeRoundBudget3535 A P j x m a b c d hm h0 ht0 (by
   intro k hk
   obtain ⟨r,hr,hrec⟩:=hHist k (lt_le_trans A C _ _ _ hk hj)
   refine ⟨r,hr,?_⟩
   rw [hrec]
   unfold roundCost3532 ATG.PAResearch.ROOT3535.roundCost3535
   rw [add_comm A C (num M 5)]
   exact le_refl A C _)
 have hb:=add_mono_left A C _ _ (A.mul (num M 9) x) (mul_mono_left A C _ _ (num M 5) hj)
 exact le_trans A C _ _ _ (add_mono_left A C _ _ start (le_trans A C _ _ _ hh hb)) hTime
include P in
theorem roundFinalState3596(h:A.α):
 roundState3564 A P h 0=globalCut3532 A P (tailOrd3532 A P h 0):=by
 unfold roundState3564 roundOrd3532 tailOrd3532 cutMid3532
 rw [add_assoc A C]
#print axioms quotientNoninc3596
#print axioms quotBoundExact3596
#print axioms allQuotBound3596
#print axioms allStageTimeBound3596
#print axioms roundFinalState3596

include P in
theorem actualBoundedRoundStages3596(h a b c d q B n T start e W F m ip h3 h4 x:A.α)
 (hTrace:PrefixGood3253 A P q B n T T e W F)(hqEq:q=globalQ3532 A P h)
 (hTables:∀j,ltP A j h→∀parity:Bool,(∃z,j=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0)))→
   InitTables3596 A P q B e W j parity∧BlockTables3580 A P q B e W j parity∧TailTables3588 A P q B e W j (roundState3564 A P (A.succ j) 0) parity)
 (hHistory:∀j,ltP A j h→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r∧
   beta E c d (A.succ j)=A.add (beta E c d j) (roundCost3532 A P (beta E a b j) (beta E a b (A.succ j))))
 (hX0:beta E a b A.zero=x)(hTime0:beta E c d A.zero=A.zero)(hm:leP A (num M 2) m)
 (hTime:leP A (A.add start (A.add (A.mul (num M 9) x) (A.mul (num M 5) h))) T)
 (hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q B n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ m)))
 (hInit:RoundFrame3596 A P q B n T start start W (roundState3564 A P A.zero 0) x ip h3 h4 false):
 ∀j,leP A j h→RoundStage3596 A P j a b c d q B n T start W ip h3 h4:=by
 have hLive:∀j,ltP A j h→∀p:Nat,p<6→ltP A (roundState3564 A P j p) q:=by
   intro j hj p hp
   rw [hqEq]
   exact (globalCutRange3532 A P h _ (lt_le_trans A C _ _ _ (roundRange3532 A P h j p hj hp).2 (add_ge_left A _ _))).2
 have hTimes:=allStageTimeBound3596 A P h a b c d x m start T hm hX0 hTime0 hHistory hTime
 have hBound:=allQuotBound3596 A P h a b x m hm hX0 (fun j hj=>let ⟨r,hr,_⟩:=hHistory j hj;⟨r,hr⟩)
 have hXs:∀j,leP A j h→leP A (A.succ (beta E a b j)) T:=by
   intro j hj
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (hBound j hj))) hX
 exact actualRoundStages3596 A P h a b c d q B n T start e W F m ip h3 h4 x hTrace hTables hLive hHistory hX0 hTime0 hTimes hXs hM hip hh3 hh4 hBase hLeft hRight hInit
#print axioms actualBoundedRoundStages3596
end ATG.PAResearch.D3596
