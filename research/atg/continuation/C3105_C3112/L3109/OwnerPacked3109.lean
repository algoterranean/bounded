import OwnerUnique3109
import ScheduleGrid3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- One actual physical W for the literal rows of every clause of the
-- original formula, arbitrary internal owner indices. Delimiter/EOF
-- rows are not claimed here; they require a complementary selector.
include P in
theorem literalOwnersPacked3109(F N x u v T origin:A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      ∀row p s h,leP A (A.add origin row) T→literalOwnerRel3109 A P p s h row F N x u v→
        RowFrame3021 A P q b (A.mul (num M 3) N) T x W (A.add origin row) h s p A.zero:=by
  let ρ:A.Env:=Arithmetic.push F (Arithmetic.push N (Arithmetic.push x (Arithmetic.push u (fun _=>v))))
  obtain ⟨W,hst,hrank,hframe⟩:=scheduleGrid3085 A P (A.mul (num M 3) N) T x origin literalOwnerD3109 ρ
  refine ⟨W,hst,hrank,?_⟩
  intro row p s h hrow ho
  have hsrc:scheduleAt3085 A P literalOwnerD3109 ρ row h s p:=(literalOwnerExact3109 A P p s h row F N x u v).mpr ho
  refine hframe _ _ _ _ hrow hsrc ?_
  intro h' s' p' hg
  have ho':literalOwnerRel3109 A P p' s' h' row F N x u v:=(literalOwnerExact3109 A P p' s' h' row F N x u v).mp hg
  obtain ⟨hp,hs,hh⟩:=literalOwnerUnique3109 A P F N x u v row p' s' h' p s h hcount ho' ho
  exact ⟨hh,hs,hp⟩

#print axioms literalOwnersPacked3109
end ATG.PAResearch.L2781
