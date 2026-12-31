import OuterToken3417
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Arbitrary *literal* statistic over [k,run,max,F]; later instantiated
-- with raw stroke suffix and maximum. No semantic predicate oracle.
def statEnv(k run mx F:A.α):A.Env:=fun j=>match j with |0=>k|1=>run|2=>mx|_=>F

def TokenStatsCore(f:DFormula)(F k B q b n T W:A.α):Prop:=
  ∃t run mx,leP A t (paidRow A k B)∧leP A run mx∧leP A mx k∧
    WidthFrame A P q b n T t (num M 1) (tokenPos A P k) (A.succ run) mx W∧
    feval E (statEnv A k run mx F) f

-- Extra F at free index8, after [mx,run,t,k,m,B,q,b,n,T,W,F].
def statsEnv(m B q b n T W F:A.α):A.Env:=fun j=>match j with
  |0=>m|1=>B|2=>q|3=>b|4=>n|5=>T|6=>W|_=>F
def statsMap : TS:=fun j=>match j with |0=>.var 3|1=>.var 1|2=>.var 0|_=>.var 11

def statsCoreD(f:DFormula):DFormula:=.ex (.ex (.ex
  (dand (dle (.var 2) (.succ (.mul (.var 3) (.var 5))))
  (dand (dle (.var 1) (.var 0)) (dand (dle (.var 0) (.var 3))
    (dand (substF tokenMap frameD) (substF statsMap f)))))))
def statsD(f:DFormula):DFormula:=.imp (dle (.var 0) (.var 1)) (statsCoreD f)

include P in
theorem statsExact(f:DFormula)(F k m B q b n T W:A.α):
    feval E (Arithmetic.push k (statsEnv A m B q b n T W F)) (statsD f)↔
      (leP A k m→TokenStatsCore A P f F k B q b n T W):=by
  unfold statsD TokenStatsCore
  change (feval E _ (dle _ _)→feval E _ (statsCoreD f))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold statsCoreD
  change (∃t run mx,feval E (Arithmetic.push mx (Arithmetic.push run (Arithmetic.push t (Arithmetic.push k (statsEnv A m B q b n T W F))))) (dand _ _))↔_
  apply exists_congr;intro t
  apply exists_congr;intro run
  apply exists_congr;intro mx
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.substF_eval,frameDExact,directFrameExact,Arithmetic.substF_eval]
  simp only [tokenMap,statsMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,paidRow,tokenPos]
  have he:Arithmetic.envT E (Arithmetic.push mx (Arithmetic.push run (Arithmetic.push t (Arithmetic.push k (statsEnv A m B q b n T W F))))) statsMap = statEnv A k run mx F := by
    funext j;rcases j with _|_|_|j <;> rfl
  rw [he]
  rfl

def StatStep(f:DFormula)(F n m:A.α):Prop:=
  ∀k run mx,ltP A k m→leP A run mx→leP A mx k→feval E (statEnv A k run mx F) f→
    ∀a0 a1 a2:Nat,1≤a0→a0≤2→1≤a1→a1≤2→1≤a2→a2≤2→
    inputSymbolI M n (tokenPos A P k) (num M a0) F→
    inputSymbolI M n (sc M (tokenPos A P k)) (num M a1) F→
    inputSymbolI M n (sc M (sc M (tokenPos A P k))) (num M a2) F→
    if tokenValue a0 a1 a2=4 then feval E (statEnv A (A.succ k) (A.succ run) (maxStep A run mx) F) f
    else feval E (statEnv A (A.succ k) A.zero mx F) f
include P in
theorem statsAdvance(f:DFormula)(ρ:A.Env)(k m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hn:n=A.mul m (num M 3))
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T)(hk:ltP A k m)
    (hstep:StatStep A P f F n m)(hf:TokenStatsCore A P f F k (tokenBudget A m) q b n T W):
    TokenStatsCore A P f F (A.succ k) (tokenBudget A m) q b n T W:=by
  obtain ⟨t,run,mx,ht,hr,hmx,hf,hstat⟩:=hf
  obtain ⟨hStroke,hOther,hRewind,ht0,ht1,ht2⟩:=elapsedPay A P t run mx k m T ht hr hmx hk hT
  obtain ⟨hi0,hi1,hi2⟩:=tokenInputPay A P k m n hk hn
  have ht1':ltP A (sc M t) T:=by rw [scEq3005 A P];exact ht1
  have ht2':ltP A (sc M (sc M t)) T:=by rw [scEq3005 A P,scEq3005 A P];exact ht2
  have hip0:ltP A (tokenPos A P k) (sc M n):=by rw [scEq3005 A P];exact hi0
  have hip1:ltP A (sc M (tokenPos A P k)) (sc M n):=by rw [scEq3005 A P,scEq3005 A P];exact hi1
  have hip2:ltP A (sc M (sc M (tokenPos A P k))) (sc M n):=by rw [scEq3005 A P,scEq3005 A P,scEq3005 A P];exact hi2
  have hp0:ltP A A.zero (tokenPos A P k):=succ_pos A C _
  have hp1:ltP A A.zero (sc M (tokenPos A P k)):=by rw [scEq3005 A P];exact succ_pos A C _
  have hp2:ltP A A.zero (sc M (sc M (tokenPos A P k))):=by rw [scEq3005 A P];exact succ_pos A C _
  obtain ⟨a0,ha0,ha0',h0⟩:=innerSymbol A P n (tokenPos A P k) F hp0 hip0
  obtain ⟨a1,ha1,ha1',h1⟩:=innerSymbol A P n (sc M (tokenPos A P k)) F hp1 hip1
  obtain ⟨a2,ha2,ha2',h2⟩:=innerSymbol A P n (sc M (sc M (tokenPos A P k))) F hp2 hip2
  have hR':ltP A (A.add (sc M (sc M (sc M t))) run) T:=by rw [sc3Exact A P];exact hRewind
  have hTok:=wholeToken A P ρ q b n T t e W F (tokenPos A P k) run mx a0 a1 a2 ctx hr ht0 ht1' ht2' hip0 hip1 hip2 hR'
    ha0 ha0' ha1 ha1' ha2 ha2' h0 h1 h2 hf
  dsimp only at hTok
  rw [sc3Exact A P t,sc3Exact A P (tokenPos A P k),←tokenPosNext A P] at hTok
  have hst:=hstep k run mx hk hr hmx hstat a0 a1 a2 ha0 ha0' ha1 ha1' ha2 ha2' h0 h1 h2
  by_cases h:tokenValue a0 a1 a2=4
  · rw [if_pos h] at hTok hst
    have hMax:=widthMaxGrow A P run mx hr
    refine ⟨sc3 A t,A.succ run,maxStep A run mx,hStroke,hMax.1,?_,hTok,hst⟩
    unfold maxStep
    split
    · exact le_trans A C _ _ _ hmx (lt_le A _ _ (lt_self_succ A C _))
    · exact succMono A P _ _ (le_trans A C _ _ _ hr hmx)
  · rw [if_neg h] at hTok hst
    exact ⟨A.succ (A.add (sc3 A t) run),A.zero,mx,hOther,zero_le A C _,
      le_trans A C _ _ _ hmx (lt_le A _ _ (lt_self_succ A C _)),hTok,hst⟩

include P in
theorem statsAll(f:DFormula)(ρ:A.Env)(m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hn:n=A.mul m (num M 3))(hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T)
    (hbase:feval E (statEnv A A.zero A.zero A.zero F) f)(hstep:StatStep A P f F n m):
    ∀k,leP A k m→TokenStatsCore A P f F k (tokenBudget A m) q b n T W:=by
  let η:=statsEnv A m (tokenBudget A m) q b n T W F
  have hp:=tokenInitial A P ρ m q b n T e W F ctx hWrap hT
  -- Use the exact blank entry directly, retaining run=max=0.
  have ht:ltP A A.zero T:=lt_le_trans A C _ _ _ (succ_pos A C _) hT
  have hf:=widthInitial A P ρ q b n T e W F ctx hWrap ht
  have hinit:TokenStatsCore A P f F A.zero (tokenBudget A m) q b n T W:=by
    refine ⟨sc M A.zero,A.zero,A.zero,?_,zero_le A C _,zero_le A C _,?_,hbase⟩
    · unfold paidRow;rw [zero_mul A C,scEq3005 A P];exact le_refl A C _
    · unfold tokenPos;rw [zero_mul A C];exact hf
  have hb:feval E (Arithmetic.push A.zero η) (statsD f):=(statsExact A P f _ _ _ _ _ _ _ _ _).mpr (fun _=>hinit)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) (statsD f)):feval E (Arithmetic.push (A.succ k) η) (statsD f):=by
    apply (statsExact A P f _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k m:=(succ_le_lt A C _ _).mp hk
    exact statsAdvance A P f ρ k m q b n T e W F ctx hn hT hlt hstep ((statsExact A P f _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  intro k hk
  exact (statsExact A P f _ _ _ _ _ _ _ _ _).mp (expanded_induction A C (statsD f) η hb hs k) hk

#print axioms statsExact
#print axioms statsAdvance
#print axioms statsAll
end ATG.PAResearch.A3417
