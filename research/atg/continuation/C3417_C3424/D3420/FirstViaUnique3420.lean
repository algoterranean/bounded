import FirstSearch3420
import CropTraceUnique3419
namespace ATG.PAResearch.D3420
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.ROOT3415 ATG.PAResearch.Z3411 ATG.PAResearch.Z3419 ATG.PAResearch.D3412
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem rankHeaderEqual3420(q b U V:A.α)
    (hU:RankLocal3229 A P q b U)(hV:RankLocal3229 A P q b V):
    ∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a U):=by
  intro a ha
  have hb:ltP A A.zero b:=lt_le_trans A C _ _ _ (succ_pos A C A.zero) hU.2.1
  obtain ⟨i,j,he,hj⟩:=div_exists A C a b hb
  have hi:ltP A i (qSize2973 A P q):=by
    by_contra hn
    have hlo:leP A (qSize2973 A P q) i:=not_lt_le A C _ _ hn
    have hm:=mul_mono_left A C _ _ b hlo
    have hge:leP A (A.mul (qSize2973 A P q) b) a:=by
      rw [mul_comm A C (qSize2973 A P q),he]
      exact le_trans A C _ _ _ hm (add_ge_left A _ _)
    exact lt_not_le A C _ _ ha hge
  have hi':leP A i (A.succ q):=by
    rw [qSizeSucc3245 A P,scEq3005 A P] at hi
    exact (lt_succ_le A C _ _).mp hi
  have hsame:=rankCopies3237 A P V U q b i hV hU hi' j hj
  change ((M).bit (A.add (A.mul i b) j) V↔(M).bit (A.add (A.mul i b) j) U) at hsame
  rw [mul_comm A C i b,←he] at hsame
  exact hsame

-- A genuine smaller horizon is supplied by actual PA trace totality;
-- exact cross-horizon uniqueness certifies that its actual physical
-- row fields agree with the old history, rather than a chosen trajectory.
include P in
theorem firstSearchClipUnique3420(q b n T Z e U F:A.α)(v:Bool)
    (hZ:leP A Z T)(hpos:ltP A A.zero Z)
    (h:SearchPrefix3399 A P q b n T T e U F)
    (hlive:∀i,ltP A i Z→LiveAt3412 A P q b n T U i)
    (hf:(M).bit (sStateAt M q b n T Z (if v then q else sc M q)) U):
    ∃V,Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v)∧
      (M).length V=sc M (searchArea3399 A P q b n Z)∧(M).bit (searchArea3399 A P q b n Z) V∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a U))∧
      ∀i,leP A i Z→SearchCropSame3419 A P q b n T Z i U V:=by
  have hStatic:Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e U F) (staticFormula .search):=
    (formula_local _ (staticFormula_scoped .search)
      (n:=stepEnvI M q b n T A.zero A.zero) (n':=stepEnvI M q b n Z A.zero A.zero)
      (s:=stringsI M e U F) (s':=stringsI M e U F)
      (by intro j hj;interval_cases j<;>rfl) (by intro j hj;interval_cases j<;>rfl)).mp h.static
  obtain ⟨V,hV⟩:=actualSearchTraceTotal3415 A P q b n Z e U F hStatic h.lenF h.markF
  have hp:=prefixFromSearchTrace3420 A P q b n Z e V F hV
  have same:=searchCropTraceUnique3419 A P q b n T Z e U V F hZ h hp
  have rank:=rankHeaderEqual3420 A P q b U V (searchPrefixRank3411 A P q b n T e U F h) (searchPrefixRank3411 A P q b n Z e V F hp)
  have hq:leP A q (sc M q):=add_ge_left A _ _
  have live(i:A.α)(hi:ltP A i Z):LiveAt3412 A P q b n Z V i:=
    ⟨fun hb=>(hlive i hi).1 (((same i (lt_le A _ _ hi)).state q hq).mp hb),
      fun hb=>(hlive i hi).2 (((same i (lt_le A _ _ hi)).state (sc M q) (le_refl A C _)).mp hb)⟩
  have hv:leP A (if v then q else sc M q) (sc M q):=by cases v;exact le_refl A C _;exact hq
  have hflag:=((same Z (le_refl A C _)).state _ hv).mpr hf
  exact ⟨V,(firstSearchRecordExact3420 A P q b n Z e V F v).mpr ⟨hV,⟨hpos,live⟩,hflag⟩,
    hp.lenW,hp.markW,rank,same⟩

include P in
theorem searchFirstTraceChoice3420(q b n T e U F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e U F) (validNativeTraceFormula .search)):
    (∀i,leP A i T→LiveAt3412 A P q b n T U i)∨
    ∃(Z:A.α) (v:Bool) (V:A.α),ltP A A.zero Z∧leP A Z T∧
      Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v)∧
      (M).length V=sc M (searchArea3399 A P q b n Z)∧(M).bit (searchArea3399 A P q b n Z) V∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a U))∧
      ∀i,leP A i Z→SearchCropSame3419 A P q b n T Z i U V:=by
  have hp:=prefixFromSearchTrace3420 A P q b n T e U F h
  rcases searchFirstFlag3412 A P q b n T e U F hp with hall|⟨Z,v,hpos,hZ,hlive,hflag⟩
  · exact Or.inl hall
  · obtain ⟨V,hrec,hlen,hmark,hr,same⟩:=firstSearchClipUnique3420 A P q b n T Z e U F v hZ hpos hp hlive hflag
    exact Or.inr ⟨Z,v,V,hpos,hZ,hrec,hlen,hmark,hr,same⟩
#print axioms rankHeaderEqual3420
#print axioms firstSearchClipUnique3420
#print axioms searchFirstTraceChoice3420
end ATG.PAResearch.D3420
