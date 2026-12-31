import InitialBridge3495
import SearchTotal3415
import WidthCtxTrace3409
namespace ATG.PAResearch.A3521
open ATG.PAResearch.ROOT3495
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.A3425 
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.ROOT3415 ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3455
open ATG.PAResearch.Z3427 ATG.PAResearch.Z3443
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3417
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3428 ATG.PAResearch.Z3435
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Crucially retain the *full* actual valid trace rather than just the
-- width context on the history of the single chosen compiled code.
include P in
theorem compiledStartAll3521(q0 b0 E0 R0:A.α)
 (hs:Eval M (fun i=>if i=0 then q0 else b0) (fun i=>if i=0 then E0 else R0) (staticFormula .decision)):
 ∃e',∀F N T,
   @RawHead3331 M F N→GlobalRawGrammar M (GlobalRawCode M F N) N→
   leP A (grammarSetupBound3443 A P N) T→
   let q:=wrapQ A P q0
   let b:=(M).length (A.succ q)
   let n:=A.mul N (num M 3)
   ∃W row mx,
     WidthCtx A P (wrapParams A P q0 b0 E0 R0) q b n T e' W F∧
     Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e' W F) (validNativeTraceFormula .search)∧
     leP A row (grammarSetupBound3443 A P N)∧leP A row T∧leP A mx N∧
     ((mx=A.zero∧¬(∃name,Name3331 (GlobalRawCode M F N) name))∨
       ∃cap,MaxName3331 (GlobalRawCode M F N) cap∧mx=A.succ cap)∧
     ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx)
       mx (A.mul (nv M 3) N) F A.zero A.zero W:=by
 obtain ⟨b',R',e',hb',hR',hStatic,hBits,hGen⟩:=actualCompiledTrace3415 A P q0 b0 E0 R0 hs
 subst b'
 refine ⟨e',fun F N T hHead hg hbound=>?_⟩
 let q:=wrapQ A P q0
 let b:=(M).length (A.succ q)
 let n:=A.mul N (num M 3)
 let B:=paidRow A (A.succ N) (tokenBudget A N)
 obtain ⟨hlen,hbit⟩:=rawHeadWidth3427 A P F N hHead
 obtain ⟨W,hTrace,hEntry⟩:=hGen n T F hlen hbit
 have hRank:=hTrace.1.1
 rw [renameSformula_eval] at hRank
 have hRank':RankLocal3229 A P q b W:=(rankExact3229 A P _ _ _).mp hRank
 have hctx:WidthCtx A P (wrapParams A P q0 b0 E0 R0) q b n T e' W F:=
   ⟨rfl,rfl,rfl,wrapQLower A P q0,hBits,hRank',hTrace.2⟩
 have hback:leP A B (backTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hcopy:leP A (backTime A B n) (copyTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hlast:leP A (copyTime A B n) (setupTime A B n):=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hT:leP A B T:=le_trans A C _ _ _ hback (le_trans A C _ _ _ hcopy (le_trans A C _ _ _ hlast hbound))
 obtain ⟨row,mx,hpay,hmx,hMax,hf⟩:=semanticFullWidth A P (wrapParams A P q0 b0 E0 R0) N q b n T e' W F hctx rfl rfl hT
 have hp:leP A (setupTime A row n) (grammarSetupBound3443 A P N):=setupMono A P row B n hpay
 have hpT:leP A (setupTime A row n) T:=le_trans A C _ _ _ hp hbound
 have hf':=actualSetupQuery A P _ _ _ _ _ _ _ _ _ _ hctx hpT hf
 have hframe:=initialRebound3495 A P q b n T (setupTime A row n) mx F W hf'
 have hn:n=A.mul (nv M 3) N:=by
   unfold n
   rw [numNV3085 A P,mul_comm A C]
 have hframe':ReboundFrame A P q b n T (setupTime A row n) (num M 13) (A.succ n) (A.succ mx) mx (A.mul (nv M 3) N) F A.zero A.zero W:=by
   rw [←hn];exact hframe
 refine ⟨W,setupTime A row n,mx,hctx,hTrace,hp,hpT,hmx,?_,hframe'⟩
 rcases zero_or_succ A C mx with he|⟨z,he⟩
 · exact Or.inl ⟨he,(zeroMaxIffNoName3427 A P F N mx hg hMax).mp he⟩
 · exact Or.inr (positiveMaxName3427 A P F N mx hg hMax (he.symm ▸ succ_pos A C _))

#print axioms compiledStartAll3521
end ATG.PAResearch.A3521
