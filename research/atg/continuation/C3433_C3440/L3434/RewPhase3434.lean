import RewSyntax3434
import VerifierEntry3410
namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Literal table families for one of the old verifier rewind states.
-- Both Boolean cells move left; origin marker enters certified inside.
def StdRew3434(raw:List Bool)(q b s dst:Nat):Prop:=
  (∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b s a tr s tr 0 1)∧
  (∀a:Nat,a≤3→StdVerifyRow3410 raw q b s a 2 dst 2 1 1)

-- Actual raw input symbol exists at arbitrary represented position.
include P in
theorem inputSymbolExists3434(n ip F:A.α)(hip:leP A ip (sc M n)):
    ∃a:Nat,a≤3∧inputSymbolI M n ip (num M a) F:=by
  rcases zero_or_succ A C ip with rfl|⟨p,he⟩
  · exact ⟨0,by decide,Or.inl ⟨rfl,rfl⟩⟩
  · have he':ip=sc M p:=by rw [scEq3005 A P];exact he
    subst ip
    have hp:leP A p n:=(lt_succ_le A C _ _).mp ((succ_le_lt A C _ _).mp (by simpa only [scEq3005 A P] using hip))
    obtain ⟨a,_,ha,hSym⟩:=nonleftSymbol3410 A P n p F hp
    exact ⟨a,ha,by simpa only [scEq3005 A P] using hSym⟩

include P in
theorem rewindAdvance3434(raw:List Bool)(q b s dst:Nat)(hs:s<q)
    (k len n T start origin W F ip:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdRew3434 raw q b s dst)
    (hk:ltP A k len)(hi:ltP A (A.add start k) T)
    (hLen:leP A len T)(hip:leP A ip (sc M n))
    (hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr))
    (hPrev:RewCore3434 A P k len (num M q) (num M b) n T start origin W (num M s) ip):
    RewCore3434 A P (A.succ k) len (num M q) (num M b) n T start origin W (num M s) ip:=by
  obtain ⟨h,hh,hFrame⟩:=hPrev
  obtain ⟨p,hpEq⟩:=hk
  have he:h=A.succ p:=add_cancel_left A C _ _ k (hh.trans hpEq.symm)
  subst h
  have hPos:leP A (A.succ p) len:=by rw [←hh];exact add_ge_right A C _ _
  have hp:ltP A p len:=(succ_le_lt A C _ _).mp hPos
  obtain ⟨tr,htr,hRead⟩:=hPayload p hp
  have hHeadB:leP A (sc M p) T:=by rw [scEq3005 A P];exact le_trans A C _ _ _ hPos hLen
  have hFrame':EchoFrame3426 A P (num M q) (num M b) n T origin (A.add start k) W (num M s) ip (sc M p):=by
    rw [scEq3005 A P];exact hFrame
  have hNext:=verifierLeft3426 A P raw q b s s tr hs (by omega) n T origin (A.add start k) ip p W F
    hTrace hi hHeadB hip (inputSymbolExists3434 A P n ip F hip) hRead hFrame' (fun a ha=>hTable.1 a tr ha htr)
  rw [shiftedSucc2989 A P start k] at hNext
  refine ⟨p,?_,hNext⟩
  rw [succ_add A C,←(C).addS]
  exact hh

-- Whole internally long leftward verifier rewind. Candidate tape
-- compared to original row at every position; arbitrary internal head.
include P in
theorem rewindAll3434(raw:List Bool)(q b s dst:Nat)(hs:s<q)
    (len n T start origin W F ip k0:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdRew3434 raw q b s dst)
    (hEnd:leP A (A.add start len) T)(hLen:leP A len T)(hip:leP A ip (sc M n))(hk0:leP A k0 len)
    (hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip len):
    RewCore3434 A P k0 len (num M q) (num M b) n T start origin W (num M s) ip:=by
  let ρ:=rewEnv3434 A len (num M q) (num M b) n T start origin W (num M s) ip
  have h0:RewCore3434 A P A.zero len (num M q) (num M b) n T start origin W (num M s) ip:=by
    refine ⟨len,zero_add A C _,?_⟩
    rw [(C).add0];exact hBase
  have hb:feval E (Arithmetic.push A.zero ρ) rewD3434:=
    (rewExact3434 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>h0)
  have hstep(k:A.α)(hprev:feval E (Arithmetic.push k ρ) rewD3434):
      feval E (Arithmetic.push (A.succ k) ρ) rewD3434:=by
    apply (rewExact3434 A P _ _ _ _ _ _ _ _ _ _ _).mpr
    intro hK
    have hlt:ltP A k len:=(succ_le_lt A C _ _).mp hK
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact rewindAdvance3434 A P raw q b s dst hs k len n T start origin W F ip hTrace hTable hlt hi hLen hip hPayload
      ((rewExact3434 A P _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (rewExact3434 A P _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C rewD3434 ρ hb hstep k0) hk0

include P in
theorem rewindExit3434(raw:List Bool)(q b s dst:Nat)(hs:s<q)(hd:dst≤q+1)
    (len n T start origin W F ip:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdRew3434 raw q b s dst)
    (hEnd:ltP A (A.add start len) T)(hLen:leP A len T)(hip:leP A ip (sc M n))
    (hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr))
    (hMarker:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip len):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (A.add start len)) W (num M dst) ip A.zero:=by
  obtain ⟨h,hh,hFrame⟩:=rewindAll3434 A P raw q b s dst hs len n T start origin W F ip len hTrace hTable (lt_le A _ _ hEnd) hLen hip (le_refl A C _) hPayload hBase
  have he:h=A.zero:=add_cancel_left A C _ _ len (hh.trans ((C).add0 len).symm)
  subst h
  exact verifierOrigin3426 A P raw q b s dst hs hd n T origin (A.add start len) ip W F hTrace hEnd hip (inputSymbolExists3434 A P n ip F hip) hMarker hFrame hTable.2

#print axioms inputSymbolExists3434
#print axioms rewindAdvance3434
#print axioms rewindAll3434
#print axioms rewindExit3434
end ATG.PAResearch.L3434
