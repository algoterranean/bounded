import RightSyntax3506
namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def StdRight3506(raw:List Bool)(q b:Nat):Prop:=
 (∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 27 a tr 27 tr 2 1)∧
 (∀a:Nat,a≤3→StdVerifyRow3410 raw q b 27 a 2 8 2 1 1)

include P in
theorem rightAll3506(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width h L:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hLen:A.add h L=sc M width)
 (hPos:ltP A A.zero h)
 (hTape:WitnessTape3434 A P (num M q) (num M b) n T start W x width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) n T start start W (num M 27) ip h)
 (hTable:StdRight3506 raw q b):
 EchoFrame3426 A P (num M q) (num M b) n T start (A.add start L) W (num M 27) ip (sc M width):=by
 let ρ:=rightEnv3506 A L (num M q) (num M b) n T start start W ip h
 have h0:feval E (Arithmetic.push A.zero ρ) rightD3506:=
  (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0,(C).add0];exact hBase)
 have hstep(k:A.α)(hprev:feval E (Arithmetic.push k ρ) rightD3506):
  feval E (Arithmetic.push (A.succ k) ρ) rightD3506:=by
   apply (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hK
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hltHead:ltP A (A.add h k) (sc M width):=hLen ▸ (add_lt_mono_left A C _ _ h hlt)
   have hHead:leP A (A.add h k) T:=le_trans A C _ _ _ (lt_le A _ _ hltHead) hWidth
   have hHeadPos:ltP A A.zero (A.add h k):=lt_le_trans A C _ _ _ hPos (add_ge_left A h k)
   obtain he|⟨p,hp⟩:=zero_or_succ A C (A.add h k)
   · exact False.elim (lt_irrefl A C _ (he ▸ hHeadPos))
   have hp':A.add h k=sc M p:=by simpa only [scEq3005 A P] using hp
   have hP:ltP A p width:=by
     have h:=hltHead
     simp only [hp',scEq3005 A P] at h
     exact (succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp h)
   obtain ⟨tr,htr,hRead,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape hP
   obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
   have hRead':pairAtI M W (cellAtI M (num M q) (num M b) n T start J (A.add h k)) (num M tr):=hp'.symm ▸ hRead
   have hm:moveI M (A.add h k) (A.add h (A.succ k)) (num M 2):=
     Or.inr (Or.inr ⟨rfl,by rw [shiftedSucc2989 A P]⟩)
   have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
   have hNext:=echoStep3426 A P raw q b 27 a tr 27 2 1 hq (by omega)
     n T start (A.add start k) ip ip (A.add h k) (A.add h (A.succ k)) W F hTrace hi hHead hip hSym hRead'
     ((rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
     (hTable.1 a tr ha htr) hm hIM
   simpa only [shiftedSucc2989 A P] using hNext
 have hh:EchoFrame3426 A P (num M q) (num M b) n T start (A.add start L) W (num M 27) ip (A.add h L):=
  (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C rightD3506 ρ h0 hstep L) (le_refl A C _)
 simpa only [hLen] using hh

include P in
theorem rightExit3506(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start i ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:WitnessTape3434 A P (num M q) (num M b) n T start W x width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) n T start i W (num M 27) ip (sc M width))
 (hTable:StdRight3506 raw q b):
 EchoFrame3426 A P (num M q) (num M b) n T start (sc M i) W (num M 8) ip (sc M width):=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 exact echoStep3426 A P raw q b 27 a 2 8 1 1 hq (by omega) n T start i ip ip
  (sc M width) (sc M width) W F hTrace hi hWidth hip hSym hTape.2.1 hBase (hTable.2 a ha)
  (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))

#print axioms rightAll3506
#print axioms rightExit3506
end ATG.PAResearch.L3506
