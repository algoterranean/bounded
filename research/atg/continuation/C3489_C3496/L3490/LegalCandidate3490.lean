import UnsafeExecution3490
import InRangeCandidate3482
namespace ATG.PAResearch.L3490
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem validRange3490(F m w width:A.α)(hW:(M).length w=sc M width)(hVal:GlobalRawVerifier M F w m):
 WidthBound3482 A P F m width:=by
 obtain ⟨_,_,_,c,hLen,_,hUpper,_,_⟩:=hVal
 have he:sc M (sc M c)=sc M width:=hLen.symm.trans hW
 rw [scEq3005 A P (sc M c),scEq3005 A P c,scEq3005 A P width] at he
 have hc:A.succ c=width:=(C).inj _ _ he
 intro t L h j a p hl
 rw [←hc];exact (lt_succ_le A C _ _).mpr (hUpper t L h j a p hl)

-- Actual original GlobalRawVerifier precisely classifies the complete
-- legal nonempty candidate phase at ARBITRARY candidate width. A
-- rejected candidate reaches carry22 with head1; valid reaches q.
include P in
theorem legalCandidate3490(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)(hShort:ShortMachine3490 raw q b inside)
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
 by_cases hNames:WidthBound3482 A P F m width
 · exact inRangeCandidate3482 A P raw q b inside outside F m w width T origin i W hNon hF hFM hGrammar hW hWM hNames
     hTrace hMachine hWidth hTape hBase hBudget h22 hFinal
 · have hBad:∃t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧HugeLiteral3490 A P F m t L width:=by
     by_contra hn;apply hNames;intro t L hg j a p hl
     by_contra hh;exact hn ⟨t,L,hg,j,a,p,hl,not_lt_le A C _ _ hh⟩
   obtain ⟨t,L,hg,hw⟩:=hBad
   have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
   obtain ⟨r,ip,hr,hFrame⟩:=unsafeExecution3490 A P raw q b inside outside F m w width T origin i W hGrammar
     ⟨t,L,hg,Or.inr hw⟩ hTrace hMachine hShort h22 hWidth hTape hBase hB
   refine ⟨r,ip,false,le_trans A C _ _ _ hr (lt_le A _ _ (lt_self_succ A C _)),?_,by simpa using hFrame⟩
   constructor
   · intro h;cases h
   · intro h;exact False.elim (hNames (validRange3490 A P F m w width hW h))
#print axioms validRange3490
#print axioms legalCandidate3490
end ATG.PAResearch.L3490
