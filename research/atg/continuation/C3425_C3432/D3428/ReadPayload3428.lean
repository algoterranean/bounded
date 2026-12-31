import CropRecord3420
import OutputAdvance3379
import PayloadUnique3205
namespace ATG.PAResearch.D3428
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3420
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact actual output, not a selected prefix: the hot length is read
-- from the physical row and the marked numeric word retains all bits.
structure SearchReadback3428(q b n T i W l v:A.α):Prop where
  bounded:leP A l T
  hot:(M).bit (sOutLen M q b n T i l) W
  len:(M).length v=A.succ l
  marker:(M).bit l v
  bits:∀j,ltP A j l→((M).bit j v↔(M).bit (sOutBit M q b n T i j) W)

include P in
theorem searchReadbackTotal3428(q b n T i W:A.α)(h:sOutputShape M q b n T i W):
    ∃l v,SearchReadback3428 A P q b n T i W l v∧leP A l i:=by
  obtain ⟨l,hli,hl,hL,_⟩:=h
  obtain ⟨v,hv,hm,hvBits⟩:=readPhysicalPayload A P q b n T i W l
  exact ⟨l,v,⟨hl,(hL l hl).mpr rfl,hv,hm,hvBits⟩,hli⟩

include P in
theorem searchReadbackElapsed3428(q b n T i W l v:A.α)(h:sOutputShape M q b n T i W)
    (R:SearchReadback3428 A P q b n T i W l v):leP A l i:=by
  obtain ⟨l',hli,hl',hL,_⟩:=h
  exact ((hL l R.bounded).mp R.hot).symm ▸ hli

-- Actual little-endian numeric marked-word extensionality.
include P in
theorem markedReadbackUnique3428(l a b:A.α)
    (ha:(M).length a=A.succ l)(hb:(M).length b=A.succ l)
    (h:∀j,ltP A j l→((M).bit j a↔(M).bit j b)):a=b:=by
  apply actual_payload_unique A P a b (A.succ l)
    (length_le_div_zero A P _ _ (by rw [ha];exact le_refl A C _))
    (length_le_div_zero A P _ _ (by rw [hb];exact le_refl A C _))
  intro j hj
  rcases (lt_succ_cases A C j l).mp hj with hj'|he
  · exact h j hj'
  · subst j
    exact ⟨fun _=>actual_last_bit A P b l hb,fun _=>actual_last_bit A P a l ha⟩
include P in
theorem searchReadbackUnique3428(q b n T i W l v l' v':A.α)
    (h:sOutputShape M q b n T i W)
    (R:SearchReadback3428 A P q b n T i W l v)
    (S:SearchReadback3428 A P q b n T i W l' v'):
    l=l'∧v=v':=by
  have he:=outputLength_unique A P q b n T i W l l' h R.bounded S.bounded R.hot S.hot
  subst l'
  exact ⟨rfl,markedReadbackUnique3428 A P l v v' R.len S.len
    (fun j hj=>(R.bits j hj).trans (S.bits j hj).symm)⟩

include P in
theorem firstSearchReadback3428(q b n T e W F:A.α)(sign:Bool)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 sign)):
    ∃l v,SearchReadback3428 A P q b n T T W l v∧
      ∀l' v',SearchReadback3428 A P q b n T T W l' v'→l'=l∧v'=v:=by
  have hp:=prefixFromSearchTrace3420 A P q b n T e W F ((firstSearchRecordExact3420 A P q b n T e W F sign).mp h).1
  have hs:=(hp.shape T (le_refl A C _)).2.2.2
  obtain ⟨l,v,R,_⟩:=searchReadbackTotal3428 A P q b n T T W hs
  exact ⟨l,v,R,fun l' v' R'=>searchReadbackUnique3428 A P q b n T T W l' v' l v hs R' R⟩

#print axioms searchReadbackTotal3428
#print axioms searchReadbackElapsed3428
#print axioms markedReadbackUnique3428
#print axioms searchReadbackUnique3428
#print axioms firstSearchReadback3428
end ATG.PAResearch.D3428
