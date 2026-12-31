import RewindSyntax3410
import CandidateStable3402
namespace ATG.PAResearch.L3410
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem pairTwoBits3410(W pos:A.α)(h:pairAtI M W pos (num M 2)):twoBits3346 A P W pos:=by
  rcases h with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
  · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
  · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
  · exact ⟨h0,h1⟩

include P in
theorem rewindAdvance3410(raw:List Bool)(q b:Nat)(hq:20<q)
    (k n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRewind3410 raw q b)
    (hk:ltP A k (A.succ n))(hi:ltP A (A.add start k) T)
    (h:RewindCore3410 A P k n (num M q) (num M b) T start W):
    RewindCore3410 A P (A.succ k) n (num M q) (num M b) T start W:=by
  obtain ⟨ip,hold,hst,hin,hh,hmark⟩:=h
  obtain ⟨p,hpEq⟩:=hk
  have he:ip=A.succ p:=add_cancel_left A C _ _ k (hold.trans hpEq.symm)
  subst ip
  let row:=A.add start k
  have hpS:leP A (A.succ p) (A.succ n):=by rw [←hold];exact add_ge_right A C _ _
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
  obtain ⟨hs',hi',hh',_,hw,_⟩:=verifyStep3410 A P raw q b 18 a 2 18 2 1 0 (by omega) (by omega)
    n T row (sc M p) p A.zero A.zero W F hTrace hi (zero_le A C _) hip hst hin' hSym hh hRead (hTable.1 a ha ha') hMove hIM
  have hr:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
  rw [hr] at hs' hi' hh' hw
  refine ⟨p,?_,hs',hi',hh',pairTwoBits3410 A P _ _ hw⟩
  rw [succ_add A C,←(C).addS]
  exact hold

include P in
theorem rewindAllAt3410(raw:List Bool)(q b:Nat)(hq:20<q)
    (n T start W F k0:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRewind3410 raw q b)
    (hEnd:leP A (A.add start (A.succ n)) T)(hk0:leP A k0 (A.succ n))
    (hBase:RewindCore3410 A P A.zero n (num M q) (num M b) T start W):
    RewindCore3410 A P k0 n (num M q) (num M b) T start W:=by
  let ρ:=rewindEnv3410 A n (num M q) (num M b) T start W
  have hb:feval E (Arithmetic.push A.zero ρ) rewindD3410:=
    (rewindExact3410 A P _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) rewindD3410):
      feval E (Arithmetic.push (A.succ k) ρ) rewindD3410:=by
    apply (rewindExact3410 A P _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k (A.succ n):=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact rewindAdvance3410 A P raw q b hq k n T start W F hTrace hTable hlt hi
      ((rewindExact3410 A P _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt))
  exact (rewindExact3410 A P _ _ _ _ _ _ _).mp (expanded_induction A C rewindD3410 ρ hb hs k0) hk0

include P in
theorem rewindExit3410(raw:List Bool)(q b:Nat)(hq:20<q)
    (n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRewind3410 raw q b)
    (hEnd:ltP A (A.add start (A.succ n)) T)
    (hBase:RewindCore3410 A P A.zero n (num M q) (num M b) T start W):
    let row:=A.succ (A.add start (A.succ n))
    (M).bit (stateAtI M (num M q) (num M b) n T row (num M 20)) W∧
    (M).bit (inputAtI M (num M q) (num M b) n T row (M).one) W∧
    (M).bit (headAtI M (num M q) (num M b) n T row J A.zero) W∧
    twoBits3346 A P W (cellAtI M (num M q) (num M b) n T row J A.zero):=by
  obtain ⟨ip,hold,hst,hin,hh,hmark⟩:=rewindAllAt3410 A P raw q b hq n T start W F (A.succ n) hTrace hTable (lt_le A _ _ hEnd) (le_refl A C _) hBase
  have he:ip=A.zero:=add_cancel_left A C _ _ (A.succ n) (hold.trans ((C).add0 (A.succ n)).symm)
  subst ip
  let row:=A.add start (A.succ n)
  have hSym:inputSymbolI M n A.zero (num M 0) F:=Or.inl ⟨rfl,rfl⟩
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T row J A.zero) (num M 2):=
    Or.inr (Or.inr ⟨rfl,hmark.1,hmark.2⟩)
  have hMove:moveI M A.zero A.zero (num M 1):=by
    rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hp:ltP A A.zero (sc M n):=by rw [scEq3005 A P];exact succ_pos A C _
  have hIM:inputMoveI M A.zero (M).one (num M 2) (sc M n):=
    Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hp,(zero_add A C _).symm⟩⟩)
  obtain ⟨hs',hi',hh',_,hw,_⟩:=verifyStep3410 A P raw q b 18 0 2 20 2 1 2 (by omega) (by omega)
    n T row A.zero (M).one A.zero A.zero W F hTrace hEnd (zero_le A C _) (zero_le A C _) hst hin hSym hh hRead hTable.2 hMove hIM
  rw [scEq3005 A P row] at hs' hi' hh' hw
  exact ⟨hs',hi',hh',pairTwoBits3410 A P _ _ hw⟩

-- Compose actual state/input coverage with full candidate tape stability
-- over the entire n+2-row rewind including marker exit.
include P in
theorem rewindFrame3410(raw:List Bool)(q b:Nat)(hq:20<q)
    (n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
    (hEnd:ltP A (A.add start (A.succ n)) T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T start W (num M 18) (sc M n) A.zero):
    VerifierFrame3410 A P (num M q) (num M b) n T (A.succ (A.add start (A.succ n))) W (num M 20) (M).one A.zero:=by
  let q':=num M q;let b':=num M b
  let len:=A.succ (A.succ n)
  let row:=A.succ (A.add start (A.succ n))
  have hRBase:RewindCore3410 A P A.zero n q' b' T start W:=by
    refine ⟨A.succ n,zero_add A C _,?_⟩
    rw [(C).add0]
    obtain ⟨hs,hin,hh,hCells⟩:=hBase
    refine ⟨hs,?_,hh,?_⟩
    · rw [←scEq3005 A P];exact hin
    · have hw:pairAtI M W (cellAtI M q' b' n T start J A.zero) (num M 2):=by
        simpa [candidateCell3402] using hCells A.zero (zero_le A C _)
      exact pairTwoBits3410 A P _ _ hw
  have hS(k:A.α)(hk:ltP A k len):
      ∃ip,leP A ip (sc M n)∧(M).bit (stateAtI M q' b' n T (A.add start k) (num M 18)) W∧
        (M).bit (inputAtI M q' b' n T (A.add start k) ip) W∧(18=4→ip≠sc M n):=by
    obtain ⟨ip,hold,hst,hin,_,_⟩:=rewindAllAt3410 A P raw q b hq n T start W F k hTrace hTable (lt_le A _ _ hEnd) ((lt_succ_le A C _ _).mp hk) hRBase
    have hIp:leP A ip (sc M n):=by rw [scEq3005 A P,←hold];exact add_ge_right A C _ _
    exact ⟨ip,hIp,hst,hin,by omega⟩
  have hLen:A.add start len=row:=(C).addS _ _
  have hStable:=stableCandidateSegment3402 A P raw q b 18 (by omega) (by decide) len n T start W F A.zero
    hTrace hEcho (by rw [hLen];exact (succ_le_lt A C _ _).mpr hEnd) (zero_le A C _) hS hBase.2.2.1
  rw [hLen] at hStable
  obtain ⟨hs,hin,hh,hm⟩:=rewindExit3410 A P raw q b hq n T start W F hTrace hTable hEnd hRBase
  exact ⟨hs,hin,hh,fun p hp=>(pairTransport3245 A P W W _ _ _ (hStable.2 p hp).1 (hStable.2 p hp).2).mp (hBase.2.2.2 p hp)⟩

#print axioms pairTwoBits3410
#print axioms rewindAdvance3410
#print axioms rewindAllAt3410
#print axioms rewindExit3410
#print axioms rewindFrame3410
end ATG.PAResearch.L3410
