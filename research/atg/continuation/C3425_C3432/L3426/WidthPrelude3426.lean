import WidthStablePhase3426
import TokenEntry3410
namespace ATG.PAResearch.L3426
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3
open ATG.PAResearch.L3410 ATG.PAResearch.L3394 ATG.PAResearch.L3402


def WidthFrame3426(q b n T row W h:A.α):Prop:=
  (M).bit (headAtI M q b n T row J h) W ∧ Measured3394 A P q b n T row n W

-- Actual width cells characterized by Measured3394 can be transported
-- between arbitrary rows of this same packed physical grid.
include P in
theorem measuredKeep3426(q b n T row row' W:A.α)
    (hPast:Measured3394 A P q b n T row n W)(hSize:leP A (A.succ n) T)
    (hKeep:∀p,leP A p T→
      ((M).bit (cellAtI M q b n T row J p) W↔(M).bit (cellAtI M q b n T row' J p) W)∧
      ((M).bit (sc M (cellAtI M q b n T row J p)) W↔(M).bit (sc M (cellAtI M q b n T row' J p)) W)):
    Measured3394 A P q b n T row' n W:=by
  obtain ⟨hAll,hL,hR⟩:=hPast
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C n)) hSize)
    have hBits:=hKeep (A.succ p) hb
    obtain ⟨h0,h1⟩:=hAll p hp
    exact ⟨fun hx=>h0 (hBits.1.mpr hx),hBits.2.mp h1⟩
  · have hb:=hKeep A.zero (zero_le A C _)
    exact ⟨hb.1.mp hL.1,fun hx=>hL.2 (hb.2.mpr hx)⟩
  · have hb:=hKeep (A.succ n) hSize
    exact ⟨hb.1.mp hR.1,fun hx=>hR.2 (hb.2.mpr hx)⟩

include P in
theorem widthFrameEcho3426(raw:List Bool)(q b z:Nat)(hz:z<q)
    (n T row W F h:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A row T)(ho:leP A h T)(hSize:leP A (A.succ n) T)
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T row (num M z)) W)
    (hBase:WidthFrame3426 A P (num M q) (num M b) n T row W h)
    (hTable:StdWidthUntouched3426 raw q b z):
    WidthFrame3426 A P (num M q) (num M b) n T (sc M row) W h:=by
  obtain ⟨hh,hkeep⟩:=widthUntouched3426 A P raw q b z hz n T row h W F hTrace hi ho hSt hBase.1 hTable
  exact ⟨hh,measuredKeep3426 A P _ _ _ _ _ _ _ hBase.2 hSize hkeep⟩

-- Actual cap states consume only cap tape4; width head remains0.
include P in
theorem widthCap3426(raw:List Bool)(q b:Nat)(hq:14≤q)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (ht:ltP A (sc M (sc M i)) T)(hSize:leP A (A.succ n) T)
    (hCap:StdFirstCap3402 raw q b)
    (hWidth:StdWidthUntouched3426 raw q b 8∧StdWidthUntouched3426 raw q b 10∧StdWidthUntouched3426 raw q b 12)
    (hBase:CapFrame3402 A P 0 (num M q) (num M b) n T i W)
    (hMeas:WidthFrame3426 A P (num M q) (num M b) n T i W A.zero):
    WidthFrame3426 A P (num M q) (num M b) n T (sc M (sc M (sc M i))) W A.zero:=by
  have h12:ltP A (sc M i) (sc M (sc M i)):=by rw [scEq3005 A P (sc M i)];exact lt_self_succ A C _
  have h01:ltP A i (sc M i):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have h1:ltP A (sc M i) T:=lt_le_trans A C _ _ _ h12 (lt_le A _ _ ht)
  have h0:ltP A i T:=lt_le_trans A C _ _ _ h01 (lt_le A _ _ h1)
  have hc1:=firstCapAdvance3402 A P raw q b 0 hq (by decide) n T i W F hTrace h0 hCap hBase
  have hc2:=firstCapAdvance3402 A P raw q b 1 hq (by decide) n T (sc M i) W F hTrace h1 hCap hc1
  have hw1:=widthFrameEcho3426 A P raw q b 8 (by omega) n T i W F A.zero hTrace h0 (zero_le A C _) hSize hBase.1 hMeas hWidth.1
  have hw2:=widthFrameEcho3426 A P raw q b 10 (by omega) n T (sc M i) W F A.zero hTrace h1 (zero_le A C _) hSize hc1.1 hw1 hWidth.2.1
  exact widthFrameEcho3426 A P raw q b 12 (by omega) n T (sc M (sc M i)) W F A.zero hTrace ht (zero_le A C _) hSize hc2.1 hw2 hWidth.2.2

-- Actual width tape through seal state14 and left sentinel state16.
include P in
theorem widthSeal3426(raw:List Bool)(q b:Nat)(hq:20<q)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M i) T)(ho:leP A (M).one T)(hSize:leP A (A.succ n) T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M 14) (sc M n) (M).one)
    (hMeas:WidthFrame3426 A P (num M q) (num M b) n T i W A.zero)
    (hTable:StdSeal3410 raw q b)
    (hWidth:StdWidthUntouched3426 raw q b 14∧StdWidthUntouched3426 raw q b 16):
    WidthFrame3426 A P (num M q) (num M b) n T (sc M (sc M i)) W A.zero:=by
  have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
  have hSym:inputSymbolI M n (sc M n) (num M 3) F:=Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hIM:inputMoveI M (sc M n) (sc M n) (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have hML:moveI M (M).one A.zero (num M 0):=Or.inl ⟨rfl,Or.inr (zero_add A C _).symm⟩
  have h1:=verifyMarkerStep3410 A P raw q b 14 3 16 0 1 (by omega) (by omega)
    n T i (sc M n) (sc M n) (M).one A.zero W F hTrace hi0 ho (le_refl A C _) hSym (Or.inr rfl) hBase hTable.1 hML hIM
  have hw1:=widthFrameEcho3426 A P raw q b 14 (by omega) n T i W F A.zero hTrace hi0 (zero_le A C _) hSize hBase.1 hMeas hWidth.1
  exact widthFrameEcho3426 A P raw q b 16 (by omega) n T (sc M i) W F A.zero hTrace hi (zero_le A C _) hSize h1.1 hw1 hWidth.2

-- Full arbitrary internal raw-input rewind n+2 physical steps, actual
-- measured width and head retained in same genuine grid.
include P in
theorem widthRewind3426(raw:List Bool)(q b:Nat)(hq:20<q)
    (n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdInputRewind3410 raw q b)(hWidth:StdWidthUntouched3426 raw q b 18)
    (hEnd:ltP A (A.add start (A.succ n)) T)(hSize:leP A (A.succ n) T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T start W (num M 18) (sc M n) A.zero)
    (hMeas:WidthFrame3426 A P (num M q) (num M b) n T start W A.zero):
    WidthFrame3426 A P (num M q) (num M b) n T (A.succ (A.add start (A.succ n))) W A.zero:=by
  let q':=num M q;let b':=num M b
  let len:=A.succ (A.succ n)
  let row:=A.succ (A.add start (A.succ n))
  have hRBase:RewindCore3410 A P A.zero n q' b' T start W:=by
    refine ⟨A.succ n,zero_add A C _,?_⟩
    rw [(C).add0]
    obtain ⟨hs,hin,hh,hCells⟩:=hBase
    refine ⟨hs,?_,hh,?_⟩
    · rw [←scEq3005 A P];exact hin
    · have hw:pairAtI M W (cellAtI M q' b' n T start (num M 2) A.zero) (num M 2):=by
        simpa [candidateCell3402] using hCells A.zero (zero_le A C _)
      exact pairTwoBits3410 A P _ _ hw
  have hS(k:A.α)(hk:ltP A k len):
      (M).bit (stateAtI M q' b' n T (A.add start k) (num M 18)) W:=by
    obtain ⟨_,_,hst,_,_,_⟩:=rewindAllAt3410 A P raw q b hq n T start W F k hTrace hTable (lt_le A _ _ hEnd) ((lt_succ_le A C _ _).mp hk) hRBase
    exact hst
  have hLen:A.add start len=row:=(C).addS _ _
  have hStable:=widthStableSegment3426 A P raw q b 18 (by omega) len n T start W F A.zero
    hTrace hWidth (by rw [hLen];exact (succ_le_lt A C _ _).mpr hEnd) (zero_le A C _) hS hMeas.1
  rw [hLen] at hStable
  exact ⟨hStable.1,measuredKeep3426 A P q' b' n T start row W hMeas.2 hSize hStable.2⟩

#print axioms measuredKeep3426
#print axioms widthFrameEcho3426
#print axioms widthCap3426
#print axioms widthSeal3426
#print axioms widthRewind3426
end ATG.PAResearch.L3426
