import CapCandidate3410
import VerifierRow3410
namespace ATG.PAResearch.L3410
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def VerifierFrame3410(q b n T row W state ip h:A.α):Prop:=
  (M).bit (stateAtI M q b n T row state) W∧
  (M).bit (inputAtI M q b n T row ip) W∧
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→pairAtI M W (cellAtI M q b n T row J p) (candidateCell3402 A P p)

-- Echo a genuine candidate sentinel at h=0 or h=1, actual selected
-- row may move both input and candidate heads and change state.
include P in
theorem verifyMarkerStep3410(raw:List Bool)(q b s a dst mv im:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i ip ip' h h' W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip:leP A ip (sc M n))
    (hSym:inputSymbolI M n ip (num M a) F)(hMarker:h=A.zero∨h=(M).one)
    (hFrame:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M s) ip h)
    (hTable:StdVerifyRow3410 raw q b s a 2 dst 2 mv im)
    (hMove:moveI M h h' (num M mv))
    (hIMove:inputMoveI M ip ip' (num M im) (sc M n)):
    VerifierFrame3410 A P (num M q) (num M b) n T (sc M i) W (num M dst) ip' h':=by
  classical
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M 2):=by
    simpa [candidateCell3402,hMarker] using hFrame.2.2.2 h ho
  obtain ⟨hst,hin,hh,_,hw,hKeep⟩:=verifyStep3410 A P raw q b s a 2 dst 2 mv im hs hd n T i ip ip' h h' W F hTrace hi ho hip hFrame.1 hFrame.2.1 hSym hFrame.2.2.1 hRead hTable hMove hIMove
  refine ⟨hst,hin,hh,fun p hp=>?_⟩
  by_cases he:p=h
  · subst p;simpa [candidateCell3402,hMarker] using hw
  · have hh:=hKeep p hp he
    exact (pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp (hFrame.2.2.2 p hp)

def StdSeal3410(raw:List Bool)(q b:Nat):Prop:=
  StdVerifyRow3410 raw q b 14 3 2 16 2 0 1∧
  StdVerifyRow3410 raw q b 16 3 2 18 2 1 1

-- Actual old verifier seal and left marker rows 14→16→18. Position
-- starts at empty candidate right sentinel, then rewinds to left.
include P in
theorem sealToInleft3410(raw:List Bool)(q b:Nat)(hq:20<q)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M i) T)(ho:leP A (M).one T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M 14) (sc M n) (M).one)
    (hTable:StdSeal3410 raw q b):
    VerifierFrame3410 A P (num M q) (num M b) n T (sc M (sc M i)) W (num M 18) (sc M n) A.zero:=by
  have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
  have hSym:inputSymbolI M n (sc M n) (num M 3) F:=Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hIM:inputMoveI M (sc M n) (sc M n) (num M 1) (sc M n):=by
    rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hML:moveI M (M).one A.zero (num M 0):=
    Or.inl ⟨rfl,Or.inr (zero_add A C _).symm⟩
  have h1:=verifyMarkerStep3410 A P raw q b 14 3 16 0 1 (by omega) (by omega)
    n T i (sc M n) (sc M n) (M).one A.zero W F hTrace hi0 ho (le_refl A C _) hSym (Or.inr rfl) hBase hTable.1 hML hIM
  have hMS:moveI M A.zero A.zero (num M 1):=by
    rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  exact verifyMarkerStep3410 A P raw q b 16 3 18 1 1 (by omega) (by omega)
    n T (sc M i) (sc M n) (sc M n) A.zero A.zero W F hTrace hi (zero_le A C _) (le_refl A C _) hSym (Or.inl rfl) h1 hTable.2 hMS hIM

-- Actual phase18 input rewind: for each possible non-left-marker
-- symbol, state18 input left/candidate stays, candidate marker echo.
def StdInputRewind3410(raw:List Bool)(q b:Nat):Prop:=
  (∀a:Nat,1≤a→a≤3→StdVerifyRow3410 raw q b 18 a 2 18 2 1 0)∧
    StdVerifyRow3410 raw q b 18 0 2 20 2 1 2

include P in
theorem nonleftSymbol3410(n p F:A.α)(hp:leP A p n):
    ∃a:Nat,1≤a∧a≤3∧inputSymbolI M n (sc M p) (num M a) F:=by
  classical
  by_cases he:p=n
  · subst p;exact ⟨3,by decide,by decide,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  · have hlt:ltP A p n:=(strictPA3085 A P _ _).mp ⟨hp,he⟩
    by_cases hb:(M).bit p F
    · exact ⟨2,by decide,by decide,Or.inr (Or.inr ⟨p,hp,(strictPA3085 A P _ _).mpr hlt,rfl,Or.inr ⟨hb,rfl⟩⟩)⟩
    · refine ⟨1,by decide,by decide,Or.inr (Or.inr ⟨p,hp,(strictPA3085 A P _ _).mpr hlt,rfl,Or.inl ⟨hb,?_⟩⟩)⟩
      exact (oneNum3370 A P).symm
#print axioms verifyMarkerStep3410
#print axioms sealToInleft3410
#print axioms nonleftSymbol3410
end ATG.PAResearch.L3410
