import WidthSelect3426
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
open ATG.PAResearch.L3410


-- Literal state/input/candidate-head frame with entire actual candidate
-- tape compared to an arbitrary origin row of the same physical grid.
def EchoFrame3426(q b n T origin row W state ip h:A.α):Prop:=
  (M).bit (stateAtI M q b n T row state) W∧
  (M).bit (inputAtI M q b n T row ip) W∧
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→
    ((M).bit (cellAtI M q b n T origin J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
    ((M).bit (sc M (cellAtI M q b n T origin J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)

-- No marker hypothesis: actual candidate symbol tr may be 0 or1,
-- including arbitrary internal head positions in genuine witness.
include P in
theorem echoStep3426(raw:List Bool)(q b s a tr dst mv im:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T origin i ip ip' h h' W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip:leP A ip (sc M n))
    (hSym:inputSymbolI M n ip (num M a) F)
    (hOrig:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J h) (num M tr))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip h)
    (hTable:StdVerifyRow3410 raw q b s a tr dst tr mv im)
    (hMove:moveI M h h' (num M mv))(hIM:inputMoveI M ip ip' (num M im) (sc M n)):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M i) W (num M dst) ip' h':=by
  classical
  have hb0:=hFrame.2.2.2 h ho
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr):=
    (pairTransport3245 A P W W _ _ _ hb0.1 hb0.2).mp hOrig
  obtain ⟨hs',hin',hh',_,hw,hKeep⟩:=verifyStep3410 A P raw q b s a tr dst tr mv im hs hd n T i ip ip' h h' W F hTrace hi ho hip hFrame.1 hFrame.2.1 hSym hFrame.2.2.1 hRead hTable hMove hIM
  refine ⟨hs',hin',hh',fun p hp=>?_⟩
  by_cases he:p=h
  · subst p;exact pairBits3269 A P W W _ _ (num M tr) hOrig hw
  · exact ⟨(hFrame.2.2.2 p hp).1.trans (hKeep p hp he).1,(hFrame.2.2.2 p hp).2.trans (hKeep p hp he).2⟩

-- Actual scanner consumes any literal stroke100/end101 at arbitrary
-- interior input and candidate indices; three physical steps with
-- candidate head +1 and exact non-mutating tape. Finite states are the
-- actual serialized mode/sg/hit/cap/seen transitions in external cert.
def StdStroke3426(raw:List Bool)(q b s0 s1 s2 s3 a tr:Nat):Prop:=
  StdVerifyRow3410 raw q b s0 2 tr s1 tr 1 2∧
  StdVerifyRow3410 raw q b s1 1 tr s2 tr 1 2∧
  StdVerifyRow3410 raw q b s2 a tr s3 tr 2 2

include P in
theorem strokeThree3426(raw:List Bool)(q b s0 s1 s2 s3 a tr:Nat)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:s3≤q+1)
    (n T i ip h W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(ho:leP A h T)
    (hp:ltP A (sc M (sc M ip)) (sc M n))
    (ha0:inputSymbolI M n ip (num M 2) F)
    (ha1:inputSymbolI M n (sc M ip) (num M 1) F)
    (ha2:inputSymbolI M n (sc M (sc M ip)) (num M a) F)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s0)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hTable:StdStroke3426 raw q b s0 s1 s2 s3 a tr):
    EchoFrame3426 A P (num M q) (num M b) n T i (sc M (sc M (sc M i))) W (num M s3)
      (sc M (sc M (sc M ip))) (sc M h):=by
  have ltSc(x:A.α):ltP A x (sc M x):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have hp1:ltP A (sc M ip) (sc M n):=lt_trans A C _ _ _ (ltSc _) hp
  have hp0:ltP A ip (sc M n):=lt_trans A C _ _ _ (ltSc _) hp1
  have hi1:ltP A (sc M i) T:=lt_trans A C _ _ _ (ltSc _) hi
  have hi0:ltP A i T:=lt_trans A C _ _ _ (ltSc _) hi1
  have hmStay:moveI M h h (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have hmRight:moveI M h (sc M h) (num M 2):=Or.inr (Or.inr ⟨rfl,rfl⟩)
  have hIM(x:A.α)(h:ltP A x (sc M n)):inputMoveI M x (sc M x) (num M 2) (sc M n):=
    Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr h,rfl⟩⟩)
  have hBase:EchoFrame3426 A P (num M q) (num M b) n T i i W (num M s0) ip h:=
    ⟨hSt,hIn,hHead,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
  have h1:=echoStep3426 A P raw q b s0 2 tr s1 1 2 hs0 (by omega) n T i i ip (sc M ip) h h W F hTrace hi0 ho (lt_le A _ _ hp0) ha0 hRead hBase hTable.1 hmStay (hIM _ hp0)
  have h2:=echoStep3426 A P raw q b s1 1 tr s2 1 2 hs1 (by omega) n T i (sc M i) (sc M ip) (sc M (sc M ip)) h h W F hTrace hi1 ho (lt_le A _ _ hp1) ha1 hRead h1 hTable.2.1 hmStay (hIM _ hp1)
  exact echoStep3426 A P raw q b s2 a tr s3 2 2 hs2 hs3 n T i (sc M (sc M i)) (sc M (sc M ip)) (sc M (sc M (sc M ip))) h (sc M h) W F hTrace hi ho (lt_le A _ _ hp) ha2 hRead h2 hTable.2.2 hmRight (hIM _ hp)

#print axioms echoStep3426
#print axioms strokeThree3426
end ATG.PAResearch.L3426
