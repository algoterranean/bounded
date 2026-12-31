import WidthSelect3426
import Carry3418
namespace ATG.PAResearch.L3426
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 3
open ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3394 ATG.PAResearch.L3402


def StdGrow3426(raw:List Bool)(q b:Nat):Prop:=
  (∀a:Nat,a≤3→StdWidthRow3426 raw q b 28 a 2 1 35 0 2 1)∧
  (∀a:Nat,a≤3→StdVerifyRow3410 raw q b 35 a 0 8 2 1 1)

noncomputable def oneCandidate3426(p:A.α):A.α:=by
  classical
  exact if p=A.zero∨p=num M 2 then num M 2 else A.zero

def OneCandidateFrame3426(q b n T row W state ip h:A.α):Prop:=
  (M).bit (stateAtI M q b n T row state) W∧
  (M).bit (inputAtI M q b n T row ip) W∧
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→pairAtI M W (cellAtI M q b n T row J p) (oneCandidate3426 A P p)

-- Actual state28 checkwidth while measured n>0, width head at slot1.
-- Empty right sentinel overwritten with bit0, move to position2;
-- newmarker35 writes actual sentinel2 and enters consume_start.
include P in
theorem growEmpty3426(raw:List Bool)(q b:Nat)(hq:35<q)
    (n T i p W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M i) T)(hp:leP A p n)(hn:ltP A A.zero n)(h2:leP A (num M 2) T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M 28) (sc M p) (M).one)
    (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T i K (M).one) W)
    (hWidth:Measured3394 A P (num M q) (num M b) n T i n W)
    (hTable:StdGrow3426 raw q b):
    OneCandidateFrame3426 A P (num M q) (num M b) n T (sc M (sc M i)) W (num M 8) (sc M p) (num M 2):=by
  classical
  have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
  have ho:leP A (M).one T:=by rw [oneNum3370 A P];exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) h2
  obtain ⟨a,_,ha,hSym⟩:=nonleftSymbol3410 A P n p F hp
  have hIP:leP A (sc M p) (sc M n):=by
    rw [scEq3005 A P,scEq3005 A P]
    obtain ⟨d,hd⟩:=hp
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hIM:inputMoveI M (sc M p) (sc M p) (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have hm1:moveI M (M).one (num M 2) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [oneNum3370 A P,scNum3370 A P]⟩)
  have hm2:moveI M (num M 2) (num M 2) (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have hb:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (M).one) (num M 2):=by
    simpa [candidateCell3402] using hBase.2.2.2 _ ho
  have hWidthRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K (M).one) (num M 1):=by
    have hx:=hWidth.1 A.zero hn
    rw [←show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)] at hx
    exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,hx.1,hx.2⟩)
  obtain ⟨hs1,hin1,hh1,_,hw1,hKeep1⟩:=widthStep3426 A P raw q b 28 a 2 1 35 0 2 1 (by omega) (by omega)
    n T i (sc M p) (sc M p) (M).one (num M 2) (M).one W F hTrace hi0 ho hIP hBase.1 hBase.2.1 hSym hBase.2.2.1 hb ho hWidthHead hWidthRead (hTable.1 a ha) hm1 hIM
  have h20:num M 2≠A.zero:=(fun he=>(by decide: (2:Nat)≠0) ((numEq3370 A P 2 0).mp he))
  have h21:num M 2≠(M).one:=by rw [oneNum3370 A P];intro he;exact (by decide: (2:Nat)≠1) ((numEq3370 A P 2 1).mp he)
  have hBlank:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J (num M 2)) (num M 0):=by
    have hOld:=hBase.2.2.2 (num M 2) h2
    simp only [candidateCell3402,h20,h21,or_self,if_false] at hOld
    exact (pairTransport3245 A P W W _ _ _ (hKeep1 _ h2 h21).1 (hKeep1 _ h2 h21).2).mp hOld
  obtain ⟨hs2,hin2,hh2,_,hw2,hKeep2⟩:=verifyStep3410 A P raw q b 35 a 0 8 2 1 1 (by omega) (by omega)
    n T (sc M i) (sc M p) (sc M p) (num M 2) (num M 2) W F hTrace hi h2 hIP hs1 hin1 hSym hh1 hBlank (hTable.2 a ha) hm2 hIM
  refine ⟨hs2,hin2,hh2,fun x hx=>?_⟩
  by_cases he2:x=num M 2
  · subst x;simpa [oneCandidate3426] using hw2
  · have hK2:=hKeep2 x hx he2
    apply (pairTransport3245 A P W W _ _ _ hK2.1 hK2.2).mp
    by_cases he1:x=(M).one
    · subst x
      have h10:(M).one≠A.zero:=by rw [oneNum3370 A P];intro he;exact (by decide:(1:Nat)≠0) ((numEq3370 A P 1 0).mp he)
      simpa [oneCandidate3426,h10,Ne.symm h21] using hw1
    · have hK1:=hKeep1 x hx he1
      apply (pairTransport3245 A P W W _ _ _ hK1.1 hK1.2).mp
      simpa [candidateCell3402,oneCandidate3426,he1,he2] using hBase.2.2.2 x hx

#print axioms growEmpty3426
end ATG.PAResearch.L3426
