import MissExecution3482
import VerifiedCandidate3474
namespace ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

def AllHit3482(F m w:A.α):Prop:=
 ∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w)
def WidthBound3482(F m width:A.α):Prop:=
 ∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width
def CapHit3482(F m width:A.α):Prop:=
 ∃t L j a p,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
   RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p∧A.succ a=width

include P in
theorem valInRange3482(F m w width:A.α)
 (hF:(M).length F=sc M (A.mul (N 3) m))
 (hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hNames:WidthBound3482 A P F m width):
 GlobalRawVerifier M F w m↔AllHit3482 A P F m w∧CapHit3482 A P F m width:=by
 constructor
 · rintro ⟨_,_,_,c,hLen,_,hUpper,hm,hHit⟩
   have he:sc M (sc M c)=sc M width:=hLen.symm.trans hW
   rw [scEq3005 A P (sc M c),scEq3005 A P c,scEq3005 A P width] at he
   have hc:A.succ c=width:=(C).inj _ _ he
   obtain ⟨t,L,j,p,hg,hl⟩:=hm
   exact ⟨hHit,t,L,j,c,p,hg,hl,hc⟩
 · rintro ⟨hHit,t,L,j,a,p,hg,hl,he⟩
   have hF':(M).length F=suc M ((M).mul (nv M 3) m):=by rw [numNV3085 A P];exact hF
   have hFM':(M).bit ((M).mul (nv M 3) m) F:=by rw [numNV3085 A P];exact hFM
   refine ⟨hF',hFM',hGrammar,a,?_,?_,?_,⟨t,L,j,p,hg,hl⟩,hHit⟩
   · have hh:sc M a=width:=(scEq3005 A P a).trans he
     change (M).length w=sc M (sc M a)
     rw [hh];exact hW
   · have hh:sc M a=width:=(scEq3005 A P a).trans he
     change (M).bit (sc M a) w
     rw [hh];exact hWM
   · intro t' L' hg' j' a' p' hl'
     have hlt:=hNames t' L' hg' j' a' p' hl'
     rw [←he] at hlt
     exact (lt_succ_le A C _ _).mp hlt

-- Entire legal nonempty *in-range* candidate classification. If any
-- original raw clause misses, carry22. If all hit, terminal marker
-- decides exact max-name cap; oversize candidate is carry22. No
-- unverified alternate validator or exotic encoding.
include P in
theorem inRangeCandidate3482(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hNames:WidthBound3482 A P F m width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h22:22<q)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 ∃r ip,∃yes:Bool,leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if yes then q else 22)) ip
   (if yes then A.zero else (M).one):=by
 classical
 have hVal:=valInRange3482 A P F m w width hF hFM hGrammar hW hWM hNames
 by_cases hHit:AllHit3482 A P F m w
 · obtain ⟨r,hr,cap,hcap,hFrame⟩:=outerFinal3474 A P raw q b inside outside F m w width T origin i W hNon
     hGrammar hNames hHit hTrace hMachine hWidth hTape hBase hBudget h22 hFinal
   refine ⟨r,tokenIp3458 A P m,cap,hr,?_,hFrame⟩
   exact hcap.trans (⟨fun h=>hVal.mpr ⟨hHit,h⟩,fun h=>(hVal.mp h).2⟩)
 · have hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
       ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w):=by
     by_contra hn; apply hHit;intro t L hg;by_contra hm;exact hn ⟨t,L,hg,hm⟩
   have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
   obtain ⟨r,ip,hr,hFrame⟩:=firstMissExecution3482 A P raw q b inside outside F m w width T origin i W
     hGrammar hNames hBad hTrace hMachine hWidth hTape hBase hB
   refine ⟨r,ip,false,le_trans A C _ _ _ hr (lt_le A _ _ (lt_self_succ A C _)),?_,by simpa using hFrame⟩
   constructor
   · intro h;cases h
   · intro h;exact False.elim (hHit (hVal.mp h).1)

#print axioms valInRange3482
#print axioms inRangeCandidate3482
end ATG.PAResearch.L3482
