import NamedAdmission3527
import CompiledAll3521
namespace ATG.PAResearch.ROOT3527
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3519 ATG.PAResearch.Z3427 ATG.PAResearch.D3428 ATG.PAResearch.D3420 ATG.PAResearch.A3521
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "pw" => powRun A P

-- Although earlier named after its first proven branch, this relation
-- contains no restriction to nonempty or variable-containing formulae.
abbrev ActualReceiptOutput3527:=ActualNamedOutput3527 A P

-- Fully discharges the *source* condition of WitnessSource3338 for
-- actual packed native search receipts. Remaining fixed universal O
-- release must run/convert this physical code, not invent a witness.
include P in
theorem allOutputSource3527(ρ:A.Env)(hD:feval A ρ PA_TDec):
 WitnessSource3338 A P (ActualReceiptOutput3527 A P):=by
 obtain ⟨q,b,e,d,hd,hsolve⟩:=PAtoAllSearch3521 A P ρ hD
 refine ⟨e,d,?_⟩
 intro F n hF hlen hs
 obtain ⟨N,width,t,W,w,hhead,hg,htpos,ht,hrec⟩:=hsolve F hs
 have hh:(M).length F=A.succ (A.mul (nv M 3) N):=by
   have hh:=hhead.1
   change (M).length F=sc M (A.mul (nv M 3) N) at hh
   rwa [scEq3005 A P] at hh
 have hn:n=A.mul (nv M 3) N:=(C).inj _ _ (hlen.symm.trans hh)
 subst n
 have htwo:twoA A=num M 2:=by rw [numSucc2973 A P 1,show num M 1=oneA A from zero_add A C _];rfl
 have ht':leP A t (pw (A.add (A.mul (nv M 3) N) (twoA A)) d):=by rwa [htwo]
 exact ⟨t,w,ht',⟨q,b,_,width,W,hh,hrec⟩,((positiveSearchReceiptExact3428 A P q b _ t e W F width w).mp hrec).2.2⟩

include P in
theorem allOPositive3527(O c:A.α)(ρ:A.Env)(hD:feval A ρ PA_TDec)
 (rel:WitnessRelease3338 A P O c (ActualReceiptOutput3527 A P)):
 PositiveFast3321 A P O:=
 witnessToPositive3338 A P O c (ActualReceiptOutput3527 A P) (allOutputSource3527 A P ρ hD) rel

-- No abstract source or all-prefix query assumption remains.
-- The two explicitly named residual machine/compiler interfaces are
-- the actual fixed O receipt release and reverse capped decision code.
include P in
theorem ordinaryFixedOEquiv3527(O c:A.α)(ρ:A.Env)
 (rel:WitnessRelease3338 A P O c (ActualReceiptOutput3527 A P))
 (sound:Sound3293 A P O)(cap:CapCompile3321 A P O):
 feval A ρ PA_TDec↔PositiveFast3321 A P O:=by
 exact ⟨fun h=>allOPositive3527 A P O c ρ h rel,positiveToOrdinary3321 A P O ρ sound cap⟩

#print axioms allOutputSource3527
#print axioms allOPositive3527
#print axioms ordinaryFixedOEquiv3527
end ATG.PAResearch.ROOT3527
