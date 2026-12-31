import Seal3522
namespace ATG.PAResearch.A3529
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Actual Full BFS ordinals: q=2202,b=12; run verify seal=1191,
-- binary left sweep=1194, original input rewind=1197.
def StdRunSeal3529(raw:List Bool):Prop:=
 (∀a tr:Nat,a≤3→tr≤2→StdVerifyRow3410 raw 2202 12 1191 a tr 1194 2 0 1)∧
 StdRew3434 raw 2202 12 1194 1197

-- The simulated source has emitted its payload but not yet written the
-- right marker. The seal is not merely an echo: it overwrites that actual
-- cell, possibly nonblank, with 2. Payload bits and left marker survive.
def ReturnedTape3529(q b n T row W w width:A.α):Prop:=
 pairAtI M W (cellAtI M q b n T row J A.zero) (num M 2)∧
 (∀p,ltP A p width→((M).bit p w→pairAtI M W (cellAtI M q b n T row J (sc M p)) (num M 1))∧
    (¬(M).bit p w→pairAtI M W (cellAtI M q b n T row J (sc M p)) (num M 0)))∧
 ∃tr:Nat,tr≤2∧pairAtI M W (cellAtI M q b n T row J (sc M width)) (num M tr)

include P in
theorem sealReturned3529(raw:List Bool)(n T i ip W F w width:A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hTable:StdRunSeal3529 raw)(hi:ltP A i T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:ReturnedTape3529 A P (num M 2202) (num M 12) n T i W w width)
 (hSt:(M).bit (stateAtI M (num M 2202) (num M 12) n T i (num M 1191)) W)
 (hIn:(M).bit (inputAtI M (num M 2202) (num M 12) n T i ip) W)
 (hHead:(M).bit (headAtI M (num M 2202) (num M 12) n T i J (sc M width)) W):
 WitnessTape3434 A P (num M 2202) (num M 12) n T (sc M i) W w width∧
 EchoFrame3426 A P (num M 2202) (num M 12) n T (sc M i) (sc M i) W (num M 1194) ip width:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 obtain ⟨tr,htr,hRead⟩:=hTape.2.2
 obtain ⟨hs,hin,hh,_,hw,hCells⟩:=verifyStep3410 A P raw 2202 12 1191 a tr 1194 2 0 1 (by decide) (by decide)
   n T i ip ip (sc M width) width W F hTrace hi hWidth hip hSt hIn hSym hHead hRead (hTable.1 a tr ha htr)
   (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 have hne:A.zero≠sc M width:=by rw [scEq3005 A P];intro h;have hh:=succ_pos A C width;rw [←h] at hh;exact not_lt_zero A C _ hh
 have hLeft:=hCells A.zero (zero_le A C _) hne
 refine ⟨⟨(pairTransport3245 A P W W _ _ _ hLeft.1 hLeft.2).mp hTape.1,hw,?_⟩,
   ⟨hs,hin,hh,fun p hp=>⟨Iff.rfl,Iff.rfl⟩⟩⟩
 intro p hp
 have hpos:ltP A (sc M p) (sc M width):=by rw [scEq3005 A P,scEq3005 A P];obtain ⟨z,hz⟩:=hp;exact ⟨z,by rw [succ_add A C,hz]⟩
 have hP:=hCells (sc M p) (le_trans A C _ _ _ (lt_le A _ _ hpos) hWidth) (fun h=>lt_irrefl A C _ (h ▸ hpos))
 exact ⟨fun hb=>(pairTransport3245 A P W W _ _ _ hP.1 hP.2).mp ((hTape.2.1 p hp).1 hb),
        fun hb=>(pairTransport3245 A P W W _ _ _ hP.1 hP.2).mp ((hTape.2.1 p hp).2 hb)⟩

include P in
theorem returnedRewind3529(raw:List Bool)(n T i ip W F w width:A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hTable:StdRunSeal3529 raw)(hEnd:ltP A (A.add (sc M i) width) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:ReturnedTape3529 A P (num M 2202) (num M 12) n T i W w width)
 (hSt:(M).bit (stateAtI M (num M 2202) (num M 12) n T i (num M 1191)) W)
 (hIn:(M).bit (inputAtI M (num M 2202) (num M 12) n T i ip) W)
 (hHead:(M).bit (headAtI M (num M 2202) (num M 12) n T i J (sc M width)) W):
 WitnessTape3434 A P (num M 2202) (num M 12) n T (sc M i) W w width∧
 EchoFrame3426 A P (num M 2202) (num M 12) n T (sc M i) (sc M (A.add (sc M i) width)) W (num M 1197) ip A.zero:=by
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A (sc M i) width) (lt_le A _ _ hEnd))
 have hLen:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 obtain ⟨hsealed,hFrame⟩:=sealReturned3529 A P raw n T i ip W F w width hTrace hTable hi hWidth hip hTape hSt hIn hHead
 have hPayload:∀p,ltP A p width→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M 2202) (num M 12) n T (sc M i) J (sc M p)) (num M tr):=by
  intro p hp
  obtain ⟨tr,htr,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hsealed hp
  exact ⟨tr,htr,hr⟩
 exact ⟨hsealed,rewindExit3434 A P raw 2202 12 1194 1197 (by decide) (by decide) width n T (sc M i) (sc M i) W F ip
  hTrace hTable.2 hEnd hLen hip hPayload hsealed.1 hFrame⟩

#print axioms sealReturned3529
#print axioms returnedRewind3529
end ATG.PAResearch.A3529
