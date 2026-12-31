import InputSyntax3529
import RewindPhase3410
import CapRewind3434
import CandidateStable3402
namespace ATG.PAResearch.A3529
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def StdInputRun3529(raw:List Bool)(q b:Nat):Prop:=
 (∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 1197 a 2 1197 2 1 0)∧
 StdVerifyRow3410 raw q b 1197 0 2 1199 2 1 2

include P in
theorem rewindAdvance3529(raw:List Bool)(q b:Nat)(hq:1199<q)
    (k n T start W F limit:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRun3529 raw q b)(hLimit:leP A limit (sc M n))
    (hk:ltP A k limit)(hi:ltP A (A.add start k) T)
    (h:RewindCore3529 A P k n (num M q) (num M b) T start W limit):
    RewindCore3529 A P (A.succ k) n (num M q) (num M b) T start W limit:=by
  obtain ⟨ip,hold,hst,hin,hh,hmark⟩:=h
  obtain ⟨p,hpEq⟩:=hk
  have he:ip=A.succ p:=add_cancel_left A C _ _ k (hold.trans hpEq.symm)
  subst ip
  let row:=A.add start k
  have hpL:leP A (A.succ p) limit:=by rw [←hold];exact add_ge_right A C _ _
  have hpS:leP A (A.succ p) (A.succ n):=le_trans A C _ _ _ hpL (by simpa only [scEq3005 A P] using hLimit)
  have hpN:leP A p n:=(lt_succ_le A C _ _).mp ((succ_le_lt A C _ _).mp hpS)
  obtain ⟨a,ha,ha',hSym⟩:=nonleftSymbol3410 A P n p F hpN
  have hin':(M).bit (inputAtI M (num M q) (num M b) n T row (sc M p)) W:=by
    rw [scEq3005 A P];exact hin
  have hip:leP A (sc M p) (sc M n):=by rw [scEq3005 A P p,scEq3005 A P n];exact hpS
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T row J A.zero) (num M 2):=
    Or.inr (Or.inr ⟨rfl,hmark.1,hmark.2⟩)
  have hMove:moveI M A.zero A.zero (num M 1):=by
    rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hIM:inputMoveI M (sc M p) p (num M 0) (sc M n):=Or.inl ⟨rfl,Or.inr rfl⟩
  obtain ⟨hs',hi',hh',_,hw,_⟩:=verifyStep3410 A P raw q b 1197 a 2 1197 2 1 0 (by omega) (by omega)
    n T row (sc M p) p A.zero A.zero W F hTrace hi (zero_le A C _) hip hst hin' hSym hh hRead (hTable.1 a ha ha') hMove hIM
  have hr:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
  rw [hr] at hs' hi' hh' hw
  refine ⟨p,?_,hs',hi',hh',pairTwoBits3410 A P _ _ hw⟩
  rw [succ_add A C,←(C).addS]
  exact hold

include P in
theorem rewindAllAt3529(raw:List Bool)(q b:Nat)(hq:1199<q)
    (n T start W F k0 limit:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRun3529 raw q b)(hLimit:leP A limit (sc M n))
    (hEnd:leP A (A.add start limit) T)(hk0:leP A k0 limit)
    (hBase:RewindCore3529 A P A.zero n (num M q) (num M b) T start W limit):
    RewindCore3529 A P k0 n (num M q) (num M b) T start W limit:=by
  let ρ:=rewindEnv3529 A n (num M q) (num M b) T start W limit
  have hb:feval E (Arithmetic.push A.zero ρ) rewindD3529:=
    (rewindExact3529 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) rewindD3529):
      feval E (Arithmetic.push (A.succ k) ρ) rewindD3529:=by
    apply (rewindExact3529 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k limit:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact rewindAdvance3529 A P raw q b hq k n T start W F limit hTrace hTable hLimit hlt hi
      ((rewindExact3529 A P _ _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt))
  exact (rewindExact3529 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C rewindD3529 ρ hb hs k0) hk0

include P in
theorem rewindExit3529(raw:List Bool)(q b:Nat)(hq:1199<q)
    (n T start W F limit:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRun3529 raw q b)(hLimit:leP A limit (sc M n))
    (hEnd:ltP A (A.add start limit) T)
    (hBase:RewindCore3529 A P A.zero n (num M q) (num M b) T start W limit):
    let row:=A.succ (A.add start limit)
    (M).bit (stateAtI M (num M q) (num M b) n T row (num M 1199)) W∧
    (M).bit (inputAtI M (num M q) (num M b) n T row (M).one) W∧
    (M).bit (headAtI M (num M q) (num M b) n T row J A.zero) W∧
    twoBits3346 A P W (cellAtI M (num M q) (num M b) n T row J A.zero):=by
  obtain ⟨ip,hold,hst,hin,hh,hmark⟩:=rewindAllAt3529 A P raw q b hq n T start W F limit limit hTrace hTable hLimit (lt_le A _ _ hEnd) (le_refl A C _) hBase
  have he:ip=A.zero:=add_cancel_left A C _ _ limit (hold.trans ((C).add0 limit).symm)
  subst ip
  let row:=A.add start limit
  have hSym:inputSymbolI M n A.zero (num M 0) F:=Or.inl ⟨rfl,rfl⟩
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T row J A.zero) (num M 2):=
    Or.inr (Or.inr ⟨rfl,hmark.1,hmark.2⟩)
  have hMove:moveI M A.zero A.zero (num M 1):=by
    rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hp:ltP A A.zero (sc M n):=by rw [scEq3005 A P];exact succ_pos A C _
  have hIM:inputMoveI M A.zero (M).one (num M 2) (sc M n):=
    Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hp,(zero_add A C _).symm⟩⟩)
  obtain ⟨hs',hi',hh',_,hw,_⟩:=verifyStep3410 A P raw q b 1197 0 2 1199 2 1 2 (by omega) (by omega)
    n T row A.zero (M).one A.zero A.zero W F hTrace hEnd (zero_le A C _) (zero_le A C _) hst hin hSym hh hRead hTable.2 hMove hIM
  rw [scEq3005 A P row] at hs' hi' hh' hw
  exact ⟨hs',hi',hh',pairTwoBits3410 A P _ _ hw⟩

#print axioms rewindAdvance3529
#print axioms rewindAllAt3529
#print axioms rewindExit3529
end ATG.PAResearch.A3529
