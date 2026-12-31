import OuterFinal3474
namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Exact positive nonempty historical checker semantics. Actual length
-- tie makes width coincide with cap+1; all raw clauses hit, maximum
-- variable attained. We prove genuine terminal YES in the supplied
-- actual live history horizon from a single initial verifier frame.
include P in
theorem validCandidate3474(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (hVal:GlobalRawVerifier M F w m)
 (hLen:(M).length w=sc M width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h22:22<q)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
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
 obtain ⟨r,hr,cap,hCap,hFrame⟩:=outerFinal3474 A P raw q b inside outside F m w width T origin i W hNon
   hGrammar hNames hHit hTrace hMachine hWidth hTape hBase hBudget h22 hFinal
 have hc:cap=true:=hCap.mpr ⟨t,L,j,c,p,hG,hL,hwidth⟩
 refine ⟨r,hr,?_⟩
 simpa only [hc,if_true] using hFrame
#print axioms validCandidate3474
end ATG.PAResearch.L3474
