import RunOuter3537
import OuterFinal3474
namespace ATG.PAResearch.A3537
open ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.PAResearch.L3434 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

local notation "N" => num M

include P in
theorem finalMarker3537(raw:List Bool)(q b s:Nat)(cap:Bool)(hs:s<q)(hq:228<q)
    (n T origin i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) (sc M n) A.zero)
    (hTable:StdVerifyRow3410 raw q b s 3 2 (if cap then q else 228) 2 1 1):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M i) W
      (num M (if cap then q else 228)) (sc M n) A.zero:=by
  have hSym:inputSymbolI M n (sc M n) (num M 3) F:=Or.inr (Or.inl ⟨rfl,rfl⟩)
  have him:inputMoveI M (sc M n) (sc M n) (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  cases cap
  · exact echoStep3426 A P raw q b s 3 2 228 1 1 hs (by omega) n T origin i (sc M n) (sc M n) A.zero A.zero W F
      hTrace hi (zero_le A C _) (le_refl A C _) hSym hRead hFrame hTable (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) him
  · exact echoStep3426 A P raw q b s 3 2 q 1 1 hs (by omega) n T origin i (sc M n) (sc M n) A.zero A.zero W F
      hTrace hi (zero_le A C _) (le_refl A C _) hSym hRead hFrame hTable (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) him


include P in
theorem outerFinal3537(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)(hNonempty:m≠A.zero)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width)
 (hHit:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h228:228<q)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 228) 2 1 1):
 ∃r:A.α,leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 ∃cap:Bool,(cap=true↔∃t L j a p,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
   RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p∧A.succ a=width)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if cap then q else 228))
   (tokenIp3458 A P m) A.zero:=by
 have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
 obtain ⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩:=outerExecution3537 A P raw q b inside outside F m w width T origin i W
   hGrammar hNames hHit hTrace hMachine hWidth hTape hBase hB
 have he:seen=true:=hSeen.mpr hNonempty
 rw [he] at hFrame
 have hlt:ltP A r T:=lt_le_trans A C _ _ _ ((lt_succ_le A C _ _).mpr hr) hBudget
 have hstep:=finalMarker3537 A P raw q b (outside true cap) cap (hMachine.outsideBound true cap) h228
   (A.mul (N 3) m) T origin r W F hTrace hlt hTape.1 hFrame (hFinal cap)
 refine ⟨sc M r,?_,cap,hCap.trans (capGlobal3474 A P F m width),hstep⟩
 rw [scEq3005 A P]
 have hh:leP A (A.succ r) (A.succ (A.add i (A.mul (N 10) m))):=by
   obtain ⟨d,hd⟩:=hr;exact ⟨d,by rw [succ_add A C,hd]⟩
 exact hh

include P in
theorem validCandidate3537(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (hVal:GlobalRawVerifier M F w m)
 (hLen:(M).length w=sc M width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3537 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h228:228<q)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 228) 2 1 1):
 ∃r,leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N q) (tokenIp3458 A P m) A.zero:=by
 obtain ⟨_,_,hGrammar,c,hCLen,_,hUpper,hMax,hHit⟩:=hVal
 have hwidth:A.succ c=width:=by
   have he:sc M (sc M c)=sc M width:=hCLen.symm.trans hLen
   rw [scEq3005 A P (sc M c),scEq3005 A P c,scEq3005 A P width] at he
   exact (C).inj _ _ he
 have hNames(t L:A.α)(hg:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L))
   (j a p:A.α)(hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p):ltP A a width:=by
   rw [←hwidth]
   exact (lt_succ_le A C _ _).mpr (hUpper t L hg j a p hl)
 obtain ⟨t,L,j,p,hG,hL⟩:=hMax
 have hAct:=gramClauseBound3474 A P F m t L hG
 have hNon:m≠A.zero:=by
   intro hm
   have h1:leP A L m:=le_trans A C _ _ _ (add_ge_right A C _ _) hAct.2.1
   exact lt_not_le A C _ _ hAct.1 (hm ▸ h1)
 obtain ⟨r,hr,cap,hCap,hFrame⟩:=outerFinal3537 A P raw q b inside outside F m w width T origin i W hNon
   hGrammar hNames hHit hTrace hMachine hWidth hTape hBase hBudget h228 hFinal
 have hc:cap=true:=hCap.mpr ⟨t,L,j,c,p,hG,hL,hwidth⟩
 refine ⟨r,hr,?_⟩
 simpa only [hc,if_true] using hFrame

#print axioms finalMarker3537
#print axioms outerFinal3537
#print axioms validCandidate3537
end ATG.PAResearch.A3537
