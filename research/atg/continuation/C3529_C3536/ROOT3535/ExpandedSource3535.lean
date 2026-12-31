import AllSource3527
import DestTable3523
namespace ATG.PAResearch.ROOT3535
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3519 ATG.PAResearch.Z3427 ATG.PAResearch.D3428 ATG.PAResearch.D3420 ATG.PAResearch.A3521 ATG.PAResearch.ROOT3527
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "pw" => powRun A P

-- Same q,b and native e used by both code expansion and the genuine
-- source receipt. R is a rank prefix certificate, not a simulated output.
def ExpandedOutput3535(Expand:A.α→A.α→A.α→A.α→A.α→Prop)(p F t w:A.α):Prop:=
 ∃q b e R n l W, Expand q b e R p ∧ (M).length F=A.succ n∧
   feval E (receiptEnv3428 A q b n t e W F l w) positiveSearchReceiptD3428

include P in
theorem receiptStatic3535(q b n t e W F l w:A.α)
 (h:feval E (receiptEnv3428 A q b n t e W F l w) positiveSearchReceiptD3428):
 Eval M (fun j=>if j=0 then q else b) (fun j=>if j=0 then e else W) (staticFormula .search):=by
 have hrec:=((positiveSearchReceiptExact3428 A P _ _ _ _ _ _ _ _ _).mp h).1
 have hs:=((firstSearchRecordExact3420 A P _ _ _ _ _ _ _ true).mp hrec).1.1
 exact (formula_local _ (staticFormula_scoped .search)
   (by intro j hj;interval_cases j<;>rfl)
   (by intro j hj;interval_cases j<;>rfl)).mp hs

-- Total represented expansion of well-formed code suffices to choose one
-- fixed *expanded p*, rather than admitting the native numeric e by mistake.
include P in
theorem expandedSource3535(Expand:A.α→A.α→A.α→A.α→A.α→Prop)
 (total:∀q b e R,Eval M (fun j=>if j=0 then q else b) (fun j=>if j=0 then e else R) (staticFormula .search)→
   ∃p,Expand q b e R p)
 (ρ:A.Env)(hD:feval A ρ PA_TDec):
 WitnessSource3338 A P (ExpandedOutput3535 A P Expand):=by
 obtain ⟨q,b,e,d,_,hsolve⟩:=PAtoAllSearch3521 A P ρ hD
 by_cases hx:∃F,NumericSat A P F
 · obtain ⟨F0,h0⟩:=hx
   obtain ⟨N0,l0,t0,R,w0,_,_,_,_,hR⟩:=hsolve F0 h0
   obtain ⟨p,hp⟩:=total q b e R (receiptStatic3535 A P _ _ _ _ _ _ _ _ _ hR)
   refine ⟨p,d,?_⟩
   intro F n hF hlen hs
   obtain ⟨N,l,t,W,w,hhead,_,_,ht,hrec⟩:=hsolve F hs
   have hh:(M).length F=A.succ (A.mul (nv M 3) N):=by
     have hh:=hhead.1
     change (M).length F=sc M (A.mul (nv M 3) N) at hh
     rwa [scEq3005 A P] at hh
   have hn:n=A.mul (nv M 3) N:=(C).inj _ _ (hlen.symm.trans hh)
   subst n
   have htwo:twoA A=num M 2:=by rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _];rfl
   have ht':leP A t (pw (A.add (A.mul (nv M 3) N) (twoA A)) d):=by rwa [htwo]
   exact ⟨t,w,ht',⟨q,b,e,R,_,l,W,hp,hh,hrec⟩,((positiveSearchReceiptExact3428 A P _ _ _ _ _ _ _ _ _).mp hrec).2.2⟩
 · exact ⟨A.zero,oneA A,fun F _ _ _ hs=>False.elim (hx ⟨F,hs⟩)⟩

#print axioms receiptStatic3535
#print axioms expandedSource3535
end ATG.PAResearch.ROOT3535
