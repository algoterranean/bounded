import CropGrid3420
import CropStep3420
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.D3404 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3419 ATG.PAResearch.D3412
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Direct crop of the old numeric word, not a fresh trajectory guessed
-- at the smaller horizon. The old history supplies every retained bit.
include P in
theorem cropFirstSearchRecord3420(q b n T Z e U F:A.α)(v:Bool)
    (hZ:leP A Z T)(hpos:ltP A A.zero Z)
    (h:SearchPrefix3399 A P q b n T T e U F)
    (hlive:∀i,ltP A i Z→LiveAt3412 A P q b n T U i)
    (hf:(M).bit (sStateAt M q b n T Z (if v then q else sc M q)) U):
    ∃V,Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v)∧
      SearchCropGrid3420 A P q b n T Z U V:=by
  obtain ⟨V,hLen,hMark,hStatic,S⟩:=searchCropGrid3420 A P q b n T Z e U F h.static
  have shape(i:A.α)(hi:leP A i Z):sShape M q b n T i U:=h.shape i (le_trans A C _ _ _ hi hZ)
  have hInit:=searchCropInit3419 A P q b n T Z e U V F hZ (S.rows A.zero (zero_le A C _)) h.init
  have newShape(i:A.α)(hi:leP A i Z):sShape M q b n Z i V:=
    searchCropShape3419 A P q b n T Z i U V hZ hi (S.rows i hi) (shape i hi)
  have newStep(i:A.α)(hi:ltP A i Z):sStep M q b n Z i e V F:=by
    have h0:leP A i Z:=lt_le A _ _ hi
    have h1:leP A (sc M i) Z:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
    exact cropSearchStep3420 A P q b n T Z i e U V F (S.rows i h0) (S.rows (sc M i) h1)
      S.rank hi hZ (shape i h0) (shape (sc M i) h1) (hlive i hi) (h.step i (lt_le_trans A C _ _ _ hi hZ))
  have newPrefix:SearchPrefix3399 A P q b n Z Z e V F:=
    ⟨hStatic,h.lenF,h.markF,hLen,hMark,hInit,newShape,newStep⟩
  have hq:leP A q (sc M q):=add_ge_left A _ _
  have newLive(i:A.α)(hi:ltP A i Z):LiveAt3412 A P q b n Z V i:=by
    obtain ⟨hq',hq''⟩:=hlive i hi
    exact ⟨fun hb=>hq' (((S.rows i (lt_le A _ _ hi)).state q hq).mp hb),
      fun hb=>hq'' (((S.rows i (lt_le A _ _ hi)).state (sc M q) (le_refl A C _)).mp hb)⟩
  have hv:leP A (if v then q else sc M q) (sc M q):=by cases v;exact le_refl A C _;exact hq
  have newFlag:=((S.rows Z (le_refl A C _)).state _ hv).mpr hf
  exact ⟨V,(firstSearchRecordExact3420 A P q b n Z e V F v).mpr
    ⟨searchPrefixFull3399 A P q b n Z e V F newPrefix,⟨hpos,newLive⟩,newFlag⟩,S⟩

include P in
theorem actualSearchFirstChoice3420(q b n T e U F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e U F) (validNativeTraceFormula .search)):
    (∀i,leP A i T→LiveAt3412 A P q b n T U i)∨
    ∃(Z:A.α) (v:Bool) (V:A.α),ltP A A.zero Z∧leP A Z T∧
      Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v)∧
      SearchCropGrid3420 A P q b n T Z U V:=by
  have H:=prefixFromSearchTrace3420 A P q b n T e U F h
  rcases searchFirstFlag3412 A P q b n T e U F H with hall|⟨z,v,hpos,hz,hlive,hflag⟩
  · exact Or.inl hall
  · obtain ⟨V,hrec,hcrop⟩:=cropFirstSearchRecord3420 A P q b n T z e U F v hz hpos H hlive hflag
    exact Or.inr ⟨z,v,V,hpos,hz,hrec,hcrop⟩
#print axioms cropFirstSearchRecord3420
#print axioms actualSearchFirstChoice3420
end ATG.PAResearch.D3420
