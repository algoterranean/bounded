import ReturnEntry3529
import EmptySat3521
namespace ATG.PAResearch.A3529
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3205 ATG.PAResearch.A3521
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.OrdinaryVerifier PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem emptyValWidth3529(F w width:A.α)(hF:@RawHead3331 M F A.zero)
 (hW:(M).length w=A.succ width)(hWM:(M).bit width w):
 Check A P rawCheckD (rawEnv A F w)↔width=A.zero:=by
 obtain ⟨hlen,hbit⟩:=emptyMarked3521 A P F hF
 constructor
 · intro h
   rcases (rawCheck_exact A P F w).mp h with hv|hempty
   · obtain ⟨N,hV⟩:=(actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F w)) (literalPAV03205 A P) (rawInputs M F w) _).mp hv
     have hN:A.zero=N:=token_count_from_lengthI (basic_facts M (literalPAV03205 A P) (rawInputs M F w)) (literalPAV03205 A P) (rawInputs M F w) F A.zero N hF.1 hV.1
     rw [←hN] at hV
     obtain ⟨_,_,_,cap,_,_,_,⟨start,L,i,p,hc,_⟩,_⟩:=hV
     obtain ⟨endp,hend,hopen,hclose,_⟩:=hc.2
     have hx:ltP A (A.add start A.zero) A.zero:=(strictPA3085 A P _ _).mp hopen.2.1
     exact False.elim (not_lt_zero A C _ hx)
   · exact (C).inj _ _ (hW.symm.trans hempty.2.2.1)
 · intro he;subst width
   exact (rawCheck_exact A P _ _).mpr (Or.inr ⟨hlen,hbit,hW,hWM⟩)

-- Full positive-arm verifier's literal right-boundary empty branch.
-- Failure returns to stage reset, never global NO.
def StdEmptyRun3529(raw:List Bool):Prop:=
 StdVerifyRow3410 raw 2202 12 1199 3 2 1204 2 2 1∧
 (∀tr:Nat,tr≤2→StdVerifyRow3410 raw 2202 12 1204 3 tr (if tr=2 then 2202 else 228) tr 1 1)

include P in
theorem emptyRelease3529(raw:List Bool)(T origin i W F w width:A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) A.zero T T (embedWord2973 A raw) W F)
 (hRows:StdEmptyRun3529 raw)(hPay:ltP A (sc M i) T)(hWidth:leP A (sc M width) T)
 (hF:@RawHead3331 M F A.zero)(hW:(M).length w=A.succ width)(hWM:(M).bit width w)
 (hTape:WitnessTape3434 A P (num M 2202) (num M 12) A.zero T origin W w width)
 (hFrame:EchoFrame3426 A P (num M 2202) (num M 12) A.zero T origin i W (num M 1199) (M).one A.zero):
 ∃yes:Bool,(yes=true↔Check A P rawCheckD (rawEnv A F w))∧
 EchoFrame3426 A P (num M 2202) (num M 12) A.zero T origin (sc M (sc M i)) W (num M (if yes then 2202 else 228)) (M).one (M).one:=by
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hPay)
 have hs:inputSymbolI M A.zero (M).one (num M 3) F:=Or.inr (Or.inl ⟨by rw [scEq3005 A P];rfl,rfl⟩)
 have hip:leP A (M).one (sc M A.zero):=by rw [scEq3005 A P];exact le_refl A C _
 have hIM:inputMoveI M (M).one (M).one (num M 1) (sc M A.zero):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hMove:moveI M A.zero (M).one (num M 2):=Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)
 have hMid:=echoStep3426 A P raw 2202 12 1199 3 2 1204 2 1 (by decide) (by decide)
   A.zero T origin i (M).one (M).one A.zero (M).one W F hTrace hi (zero_le A C _) hip hs hTape.1 hFrame hRows.1 hMove hIM
 obtain ⟨tr,htr,hRead,hTr⟩:=capRead3434 A P _ _ _ _ _ _ _ _ A.zero hTape (zero_le A C _)
 have hSc:sc M A.zero=(M).one:=by rw [scEq3005 A P];rfl
 rw [hSc] at hRead
 have hPos:leP A (M).one T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr (succ_pos A C _)) hWidth
 let yes:=if tr=2 then true else false
 have he:(if yes then 2202 else 228)=(if tr=2 then 2202 else 228):=by unfold yes;split <;> simp_all
 have hm:moveI M (M).one (M).one (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hFinal:=echoStep3426 A P raw 2202 12 1204 3 tr (if tr=2 then 2202 else 228) 1 1 (by decide) (by split <;> decide)
   A.zero T origin (sc M i) (M).one (M).one (M).one (M).one W F hTrace hPay hPos hip hs hRead hMid (hRows.2 tr htr) hm hIM
 refine ⟨yes,?_,?_⟩
 · rw [emptyValWidth3529 A P F w width hF hW hWM]
   unfold yes
   exact (show (if tr=2 then true else false)=true↔tr=2 from by by_cases h:tr=2 <;> simp [h]).trans (hTr.trans eq_comm)
 · rw [he];exact hFinal

#print axioms emptyValWidth3529
#print axioms emptyRelease3529
end ATG.PAResearch.A3529
