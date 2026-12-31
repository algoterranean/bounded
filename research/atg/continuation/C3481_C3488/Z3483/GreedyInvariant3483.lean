import FullNoGreedy3483
import YesGreedy3475
import ReboundSyntax3475
import FinalBudget3479
import AllPad3347
namespace ATG.PAResearch.Z3483
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.Z3379 ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467 ATG.PAResearch.Z3475
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open ATG.PAResearch.D3356 ATG.PAResearch.Z3347
open Arithmetic (feval teval)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- A complete local next-round invariant on the single original W_e history.
-- The current query's bits, grammar, width, satisfiability and output-prefix
-- semantics are coupled to genuine physical row data in the same W.
def GreedyPacket3483(q b n T W F cap K₀ base cost r row N U:A.α):Prop:=
  let mx:=A.succ cap
  let K:=A.mul (nv M 3) N
  leP A row T ∧ leP A r T ∧
  leP A row (A.add base (A.mul cost r)) ∧
  leP A K (queryCap3479 A P K₀ mx r) ∧
  ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx)
    mx K U r r W ∧
  ltP A A.zero N ∧ @RawHead3331 M U N ∧
  GlobalRawGrammar M (GlobalRawCode M U N) N ∧
  MaxName3331 (GlobalRawCode M U N) cap ∧ NumericSat A P U ∧
  OutPrefixSem3467 A P q b n T row W r U F

-- Free [U,N,row,r,q,b,n,T,W,F,cap,K0,base,cost].
def greedyEnv3483(U N row r q b n T W F cap K₀ base cost:A.α):A.Env:=
 fun j=>match j with
 |0=>U|1=>N|2=>row|3=>r|4=>q|5=>b|6=>n|7=>T|8=>W|9=>F|10=>cap|11=>K₀|12=>base|_=>cost

def greedyK3483:PATerm:=.mul (nTerm3101 3) (.var 1)
def greedyMX3483:PATerm:=.succ (.var 10)
def greedyReboundMap3483:TS:=fun j=>match j with
 |0=>.var 4|1=>.var 5|2=>.var 6|3=>.var 7|4=>.var 2
 |5=>coeffT3356 13|6=>.succ (.var 6)|7=>.succ greedyMX3483|8=>greedyMX3483
 |9=>greedyK3483|10=>.var 0|11=>.var 3|12=>.var 3|_=>.var 8

-- queryCap = K0+r*(3mx+12) in the archived actual bound kernel.
def greedyCap3483:PATerm:=
 .add (.var 11) (.mul (.add (.mul (nTerm3101 3) greedyMX3483) (nTerm3101 12)) (.var 3))

def greedyD3483:DFormula:=
 dand (dle (.var 2) (.var 7))
 (dand (dle (.var 3) (.var 7))
 (dand (dle (.var 2) (.add (.var 12) (.mul (.var 13) (.var 3))))
 (dand (dle greedyK3483 greedyCap3483)
 (dand (substF greedyReboundMap3483 reboundD3475)
 (dand (dlt .zero (.var 1))
 (dand (headD3339 (.var 0) (.var 1))
 (dand (validD3339 (.var 0))
 (dand (maxD3339 (.var 10) (.var 1) (.var 0))
 (dand (satD3347 (.var 0))
 (outPrefixSemD3467 (.var 4) (.var 5) (.var 6) (.var 7) (.var 2) (.var 8) (.var 3) (.var 0) (.var 9)))))))))))

include P in
theorem greedyDExact3483(U N row r q b n T W F cap K₀ base cost:A.α)
 (hr:leP A r (A.succ cap)):
 feval E (greedyEnv3483 A U N row r q b n T W F cap K₀ base cost) greedyD3483 ↔
 GreedyPacket3483 A P q b n T W F cap K₀ base cost r row N U:=by
 unfold greedyD3483 GreedyPacket3483
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,
  Arithmetic.substF_eval,headD_exact3339 A P,validD_exact3339 A P,maxD_exact3339 A P,
  outPrefixSemDExact3467 A P,satD_exact3347 A P]
 rw [reboundDExact3475 A P _ hr]
 simp only [greedyCap3483,greedyK3483,greedyMX3483,greedyReboundMap3483,greedyEnv3483,
  Arithmetic.envT,Arithmetic.teval,nTermEval3101 A P,coeffTExact3356 A P]
 rw [numNV3085 A P]
 unfold queryCap3479 unitCap3479
 constructor
 · rintro ⟨hrow,hrT,hcost,hK,hframe,hN,hhead,hvalid,hmax,hsat,hprefix⟩
   exact ⟨hrow,hrT,hcost,hK,hframe,hN,hhead,(validRaw_at3339 A P U N hhead).mp hvalid,hmax,hsat,hprefix⟩
 · rintro ⟨hrow,hrT,hcost,hK,hframe,hN,hhead,hg,hmax,hsat,hprefix⟩
   exact ⟨hrow,hrT,hcost,hK,hframe,hN,hhead,(validRaw_at3339 A P U N hhead).mpr hg,hmax,hsat,hprefix⟩

#print axioms greedyDExact3483
end ATG.PAResearch.Z3483
