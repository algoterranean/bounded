import PASearch3519
import WitnessStage3338
namespace ATG.PAResearch.ROOT3527
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3321 ATG.PAResearch.L3338
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3519 ATG.PAResearch.Z3427 ATG.PAResearch.D3428 ATG.PAResearch.D3420
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "pw" => powRun A P

-- Exact historical actual positive-output receipt relation. The physical
-- code is the original native two-work search code, not a free oracle.
def ActualNamedOutput3527(e F t w:A.α):Prop:=
 ∃q b n l W,(M).length F=A.succ n∧
    feval E (receiptEnv3428 A q b n t e W F l w) positiveSearchReceiptD3428

def NamedInput3527(F n:A.α):Prop:=
 ∃N,@RawHead3331 M F N∧ltP A A.zero N∧n=A.mul (nv M 3) N∧
   GlobalRawGrammar M (GlobalRawCode M F N) N∧∃name,Name3331 (GlobalRawCode M F N) name

include P in
theorem namedOutputSource3527(ρ:A.Env)(hD:feval A ρ PA_TDec):
 ∃e d,leP A (oneA A) d∧∀F n,NamedInput3527 A P F n→NumericSat A P F→
   ∃t w,leP A t (pw (A.add n (twoA A)) d)∧ActualNamedOutput3527 A P e F t w∧
     Check A P rawCheckD (rawEnv A F w):=by
 obtain ⟨q,b,e,d,hd,hsolve⟩:=PAtoNamedSearch3519 A P ρ hD
 refine ⟨e,d,hd,?_⟩
 intro F n hN hs
 obtain ⟨N,hhead,hpos,hn,hg,hname⟩:=hN
 subst n
 obtain ⟨cap,t,W,w,hcap,hposT,ht,hrec⟩:=hsolve F N hhead hpos hg hname hs
 have hlen:(M).length F=A.succ (A.mul (nv M 3) N):=by
   have hh:=hhead.1
   change (M).length F=sc M (A.mul (nv M 3) N) at hh
   rwa [scEq3005 A P] at hh
 have htwo:twoA A=num M 2:=by rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _];rfl
 rw [htwo]
 exact ⟨t,w,ht,⟨q,b,_,_,W,hlen,hrec⟩,((positiveSearchReceiptExact3428 A P _ _ _ _ _ _ _ _ _).mp hrec).2.2⟩

-- Exact common numeric stage simultaneously admits the genuine compiled
-- code and the actual firstRecord time, even for nonstandard e and d.
include P in
theorem namedStageAdmission3527(ρ:A.Env)(hD:feval A ρ PA_TDec):
 ∃e h,leP A (oneA A) h∧∀F n,NamedInput3527 A P F n→NumericSat A P F→
   let s:=pw (A.add n (twoA A)) h
   ∃t w,ltP A e s∧leP A t s∧ActualNamedOutput3527 A P e F t w∧Check A P rawCheckD (rawEnv A F w):=by
 obtain ⟨e,d,hd,hsource⟩:=namedOutputSource3527 A P ρ hD
 let h:=stageDegree3321 A e (oneA A) d
 refine ⟨e,h,(succ_le_lt A C _ _).mpr (succ_pos A C _),?_⟩
 intro F n hN hs
 obtain ⟨t,w,ht,hout,hval⟩:=hsource F n hN hs
 let b:=A.add n (twoA A)
 obtain ⟨he,_,hcap⟩:=stageAbsorb3321 A P n e (oneA A) d
 have hb:leP A b (pw b (oneA A)):=by rw [power_one];exact le_refl A C _
 exact ⟨t,w,he,le_trans A C _ _ _ ht (hcap b hb),hout,hval⟩

-- Discharge the StageRelease arithmetic for the actual native receipt,
-- while keeping the *specific* fixed O physical release separate.
def NamedORelease3527(O c:A.α):Prop:=
 ∀e F n s t w,NamedInput3527 A P F n→ltP A e s→leP A t s→
    ActualNamedOutput3527 A P e F t w→Check A P rawCheckD (rawEnv A F w)→
    ∃q b T W,leP A T (pw (A.add s (A.add n (twoA A))) c)∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M O W F) (firstRecord true)

-- Named branch of PositiveFast. Full fixed O theorem must still prove
-- actual NamedORelease and cover satisfiable unnamed/empty formulas.
include P in
theorem namedOPositive3527(O c:A.α)(ρ:A.Env)(hD:feval A ρ PA_TDec)
 (rel:NamedORelease3527 A P O c):
 ∃H,leP A (oneA A) H∧∀F n,NamedInput3527 A P F n→NumericSat A P F→NumericTerminal A P true O F H:=by
 obtain ⟨e,h,hh,hadmit⟩:=namedStageAdmission3527 A P ρ hD
 let H:=A.succ (A.mul (A.succ h) c)
 refine ⟨H,(succ_le_lt A C _ _).mpr (succ_pos A C _),?_⟩
 intro F n hN hs
 let b:=A.add n (twoA A)
 let s:=pw b h
 obtain ⟨t,w,he,ht,hout,hval⟩:=hadmit F n hN hs
 obtain ⟨q,b',T,W,hT,hrec⟩:=rel e F n s t w hN he ht hout hval
 have hb1:leP A (oneA A) b:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (add_ge_right A C _ _)
 have hp:leP A T (pw b H):=le_trans A C _ _ _ hT
   (le_trans A C _ _ _ (stageOverhead3321 A P n h c hh)
     (powerExpMono3321 A P b (A.mul (A.succ h) c) H hb1 (lt_le A _ _ (lt_self_succ A C _))))
 exact ATG.PAResearch.L3261.clippedClock3261 A P q b' n T (pw b H) O W F H true hrec ((powRun_graph A P _ _ _).mpr rfl) hp

#print axioms namedOutputSource3527
#print axioms namedStageAdmission3527
#print axioms namedOPositive3527
end ATG.PAResearch.ROOT3527
