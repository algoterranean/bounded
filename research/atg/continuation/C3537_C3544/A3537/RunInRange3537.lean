import RunFinal3537
import RunMiss3537
import InRangeCandidate3482
namespace ATG.PAResearch.A3537
open ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem inRangeCandidate3537(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hNames:WidthBound3482 A P F m width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h228:228<q)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 228) 2 1 1):
 ∃r ip,∃yes:Bool,leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if yes then q else 228)) ip
   A.zero:=by
 classical
 have hVal:=valInRange3482 A P F m w width hF hFM hGrammar hW hWM hNames
 by_cases hHit:AllHit3482 A P F m w
 · obtain ⟨r,hr,cap,hcap,hFrame⟩:=outerFinal3537 A P raw q b inside outside F m w width T origin i W hNon
     hGrammar hNames hHit hTrace hMachine hWidth hTape hBase hBudget h228 hFinal
   refine ⟨r,tokenIp3458 A P m,cap,hr,?_,hFrame⟩
   exact hcap.trans (⟨fun h=>hVal.mpr ⟨hHit,h⟩,fun h=>(hVal.mp h).2⟩)
 · have hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
       ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w):=by
     by_contra hn; apply hHit;intro t L hg;by_contra hm;exact hn ⟨t,L,hg,hm⟩
   have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
   obtain ⟨r,ip,hr,hFrame⟩:=firstMissExecution3537 A P raw q b inside outside F m w width T origin i W
     hGrammar hNames hBad hTrace hMachine hWidth hTape hBase hB
   refine ⟨r,ip,false,le_trans A C _ _ _ hr (lt_le A _ _ (lt_self_succ A C _)),?_,by simpa using hFrame⟩
   constructor
   · intro h;cases h
   · intro h;exact False.elim (hHit (hVal.mp h).1)


#print axioms inRangeCandidate3537
end ATG.PAResearch.A3537
