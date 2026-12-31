import ReadPayload3428
import SearchTail3412
import CropTraceUnique3419
namespace ATG.PAResearch.D3428
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379
open ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.D3412 ATG.PAResearch.Z3419 ATG.PAResearch.D3420
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem readbackCrop3428(q b n T Z i U V l v:A.α)
    (hi:leP A i Z)(hs:sOutputShape M q b n T i U)
    (same:SearchCropSame3419 A P q b n T Z i U V)
    (R:SearchReadback3428 A P q b n T i U l v):
    SearchReadback3428 A P q b n Z i V l v:=by
  have hl:leP A l Z:=le_trans A C _ _ _ (searchReadbackElapsed3428 A P q b n T i U l v hs R) hi
  refine ⟨hl,(same.len l hl).mpr R.hot,R.len,R.marker,?_⟩
  intro j hj
  exact (R.bits j hj).trans ((same.out j (le_trans A C _ _ _ (lt_le A _ _ hj) hl)).symm)
include P in
theorem readbackUncrop3428(q b n T Z i U V l v:A.α)(hZ:leP A Z T)
    (same:SearchCropSame3419 A P q b n T Z i U V)
    (R:SearchReadback3428 A P q b n Z i V l v):
    SearchReadback3428 A P q b n T i U l v:=by
  refine ⟨le_trans A C _ _ _ R.bounded hZ,(same.len l R.bounded).mp R.hot,R.len,R.marker,?_⟩
  intro j hj
  exact (R.bits j hj).trans (same.out j (le_trans A C _ _ _ (lt_le A _ _ hj) R.bounded))

-- Actual readback is the same word after any terminal suffix, not only
-- equal in the standard natural numbers or after stripping leading zeros.
include P in
theorem readbackFrozen3428(q b n T e W F z d terminal l v:A.α)
    (h:SearchPrefix3399 A P q b n T T e W F)
    (hEnd:leP A (A.add z d) T)
    (ht:leP A q terminal)(hb:leP A terminal (sc M q))
    (hflag:(M).bit (sStateAt M q b n T z terminal) W)
    (R:SearchReadback3428 A P q b n T z W l v):
    SearchReadback3428 A P q b n T (A.add z d) W l v:=by
  have same:=searchSame3404 A P q b n T z (A.add z d) W W
    (fun off ho=>(searchFrozenTail3412 A P q b n T e W F z d terminal h hEnd ht hb hflag off ho).symm)
  exact ⟨R.bounded,(same.len l R.bounded).mpr R.hot,R.len,R.marker,
    fun j hj=>(R.bits j hj).trans ((same.out j (le_trans A C _ _ _ (lt_le A _ _ hj) R.bounded)).symm)⟩
include P in
theorem clippedFirstReadback3428(q b n T Z e U F l v:A.α)(sign:Bool)
    (hZ:leP A Z T)(hpos:ltP A A.zero Z)
    (h:SearchPrefix3399 A P q b n T T e U F)
    (hlive:∀i,ltP A i Z→LiveAt3412 A P q b n T U i)
    (hf:(M).bit (sStateAt M q b n T Z (if sign then q else sc M q)) U)
    (R:SearchReadback3428 A P q b n T Z U l v):
    ∃V,Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 sign)∧
      SearchCropGrid3420 A P q b n T Z U V∧SearchReadback3428 A P q b n Z Z V l v:=by
  obtain ⟨V,hV,S⟩:=cropFirstSearchRecord3420 A P q b n T Z e U F sign hZ hpos h hlive hf
  exact ⟨V,hV,S,readbackCrop3428 A P q b n T Z Z U V l v (le_refl A C _)
    (h.shape Z hZ).2.2.2 (S.rows Z (le_refl A C _)) R⟩

include P in
theorem firstChoicePayload3428(q b n T e U F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e U F) (validNativeTraceFormula .search)):
    (∀i,leP A i T→LiveAt3412 A P q b n T U i)∨
    ∃(Z:A.α) (sign:Bool) (V l v:A.α),ltP A A.zero Z∧leP A Z T∧
      Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 sign)∧
      SearchCropGrid3420 A P q b n T Z U V∧SearchReadback3428 A P q b n Z Z V l v∧
      SearchReadback3428 A P q b n T Z U l v:=by
  rcases actualSearchFirstChoice3420 A P q b n T e U F h with hall|⟨Z,sign,V,hpos,hZ,hV,S⟩
  · exact Or.inl hall
  · obtain ⟨l,v,R,_⟩:=firstSearchReadback3428 A P q b n Z e V F sign hV
    exact Or.inr ⟨Z,sign,V,l,v,hpos,hZ,hV,S,R,readbackUncrop3428 A P q b n T Z Z U V l v hZ (S.rows Z (le_refl A C _)) R⟩

#print axioms readbackCrop3428
#print axioms readbackUncrop3428
#print axioms readbackFrozen3428
#print axioms clippedFirstReadback3428
#print axioms firstChoicePayload3428
end ATG.PAResearch.D3428
