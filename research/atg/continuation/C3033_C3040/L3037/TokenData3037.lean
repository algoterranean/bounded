import FrameLive3037
import TokenMeta3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

def dataBit3037(F j:A.α)(d:Nat):Prop:=
  (d=0∧¬(M).bit j F)∨(d=1∧(M).bit j F)

include P in
theorem dataSymbol3037(F n j:A.α)(d:Nat)(hj:ltP A j n)(hb:dataBit3037 A P F j d):
    inputSymbolI M n (A.succ j) (num M (d+1)) F:=by
  have hlt:ltI M j n:=⟨lt_le A _ _ hj,fun he=>lt_irrefl A C j (he.symm ▸ hj)⟩
  refine Or.inr (Or.inr ⟨j,lt_le A _ _ hj,hlt,(scEq3005 A P j).symm,?_⟩)
  rcases hb with ⟨rfl,hb⟩|⟨rfl,hb⟩
  · exact Or.inl ⟨hb,zero_add A C _⟩
  · exact Or.inr ⟨hb,rfl⟩

include P in
theorem dataRight3037(n j:A.α)(hj:ltP A j n):
    inputMoveI M (A.succ j) (A.succ (A.succ j)) (num M 2) (sc M n):=by
  have hlt:ltP A (A.succ j) (A.succ n):=by
    obtain ⟨d,hd⟩:=hj
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hlt':ltI M (A.succ j) (sc M n):=by
    rw [scEq3005 A P]
    exact ⟨lt_le A _ _ hlt,fun he=>lt_irrefl A C _ (he ▸ hlt)⟩
  exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨hlt',(scEq3005 A P _).symm⟩⟩)

-- Any actual source instruction whose write trit equals read, with
-- actual control/movement supplied, preserves exact represented tape.
include P in
theorem frameStableLive3037(n T x h hnext row p0 p1 cursor W F:A.α)(s a w:Nat)(hs:s<66)(ha:a<4)(hw:w<3)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hhn:leP A hnext (A.succ n))
    (haSym:inputSymbolI M n h (num M a) F)(hp0:leP A p0 T)(hp1:leP A p1 T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M s) p0 cursor)
    (f1:RowFrame3021 A P q b n T x W (sc M row) hnext (num M (liveDest3029 s a w)) p1 cursor)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p0) (num M w))
    (hinput:inputMoveI M h hnext (num M ((liveActions3029 s a w).getD 5 0)) (sc M n))
    (hmove:moveI M p0 p1 (num M ((liveActions3029 s a w).getD 6 0)))
    (hwr:(liveActions3029 s a w).getD 0 0=w):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  refine frameLive3037 A P n T x x h hnext row p0 p1 cursor cursor W F s a w hs ha hn hh hhn haSym hp0 hp1 hw hrank f0 f1 hread hinput hmove ?_
  rw [hwr]
  exact stableTapeWrite3029 A P n T x row cursor p0 W _ hp0
    (frameTape3021 A P q b n T x W row h _ _ _ f0)
    (frameTape3021 A P q b n T x W (sc M row) hnext _ _ _ f1) hread

-- Trivial-index stable tape scan can transfer the read trit across
-- packed row frames whenever the same head and tape data are present.
include P in
theorem frameReadTransfer3037(n T x row row' h h' s s' p cursor W v:A.α)
    (hp:leP A p T)
    (f0:RowFrame3021 A P q b n T x W row h s p cursor)
    (f1:RowFrame3021 A P q b n T x W row' h' s' p cursor):
    pairAtI M W (cellAtI M q b n T row A.zero p) v↔
      pairAtI M W (cellAtI M q b n T row' A.zero p) v:=by
  obtain ⟨hl,hh⟩:=frameTape3021 A P q b n T x W row h s p cursor f0 p hp
  obtain ⟨hl',hh'⟩:=frameTape3021 A P q b n T x W row' h' s' p cursor f1 p hp
  unfold pairAtI
  rw [hl,hh,hl',hh']

#print axioms dataSymbol3037
#print axioms dataRight3037
#print axioms frameStableLive3037
#print axioms frameReadTransfer3037
end ATG.PAResearch.L2781
