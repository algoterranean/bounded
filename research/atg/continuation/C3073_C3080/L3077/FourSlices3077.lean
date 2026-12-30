import TokenGrid3077
import StrokeRun3069
import LiteralRewRun3077
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

def SliceFrames3077(n T W0 W:A.α)(guard:A.α→Prop):Prop:=
  ∀i x h s head cursor,leP A i T→guard i→
    RowFrame3021 A P q b n T x W0 i h s head cursor→RowFrame3021 A P q b n T x W i h s head cursor

-- One true PA-comprehension word preserving all four specified
-- physical portions. Arbitrary internal endpoints, not just numerals.
include P in
theorem fourSlices3077(n T R1 R2 R3 W0 W1 W2 W3:A.α)
    (h12:leP A R1 R2)(h23:leP A R2 R3)
    (h0:∀u:Nat,u<476→((M).bit (num M u) W0↔nativeRankMarked2981.getD u false=true)):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧
      SliceFrames3077 A P n T W0 W (fun i=>ltP A i R1)∧
      SliceFrames3077 A P n T W1 W (fun i=>leP A R1 i∧ltP A i R2)∧
      SliceFrames3077 A P n T W2 W (fun i=>leP A R2 i∧ltP A i R3)∧
      SliceFrames3077 A P n T W3 W (fun i=>leP A R3 i):=by
  obtain ⟨W01,_,_,h01,l01,r01⟩:=spliceFrames3045 A P n T R1 W0 W1 h0
  obtain ⟨W012,_,_,h012,l012,r012⟩:=spliceFrames3045 A P n T R2 W01 W2 h01
  obtain ⟨W,_,hst,hr,l,r⟩:=spliceFrames3045 A P n T R3 W012 W3 h012
  refine ⟨W,hst,hr,?_,?_,?_,?_⟩
  · intro i x h s p c hi hlt f
    have h2:=lt_le_trans A C _ _ _ hlt h12
    have h3:=lt_le_trans A C _ _ _ h2 h23
    exact l _ _ _ _ _ _ hi h3 (l012 _ _ _ _ _ _ hi h2 (l01 _ _ _ _ _ _ hi hlt f))
  · intro i x h s p c hi hg f
    exact l _ _ _ _ _ _ hi (lt_le_trans A C _ _ _ hg.2 h23)
      (l012 _ _ _ _ _ _ hi hg.2 (r01 _ _ _ _ _ _ hi hg.1 f))
  · intro i x h s p c hi hg f
    exact l _ _ _ _ _ _ hi hg.2 (r012 _ _ _ _ _ _ hi hg.1 f)
  · exact r

#print axioms fourSlices3077
end ATG.PAResearch.L2781
