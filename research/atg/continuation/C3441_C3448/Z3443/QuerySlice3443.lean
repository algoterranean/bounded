import QueryReadback3443
import CountBridge3439
namespace ATG.PAResearch.Z3443
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.D3356 ATG.PAResearch.D3428 ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
-- The actual physical history retains input dimension n even when the
-- query has k appended payload bits. The length k is independent of n.
def QuerySlice3443(q b n T row mx k W V:A.α):Prop:=
  (M).length V=A.succ k∧(M).bit k V∧∀i,ltP A i k→
    ((M).bit i V↔(M).bit (sc M (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))) W)

include P in
theorem actualQuerySlice3443(q b n T row mx k W:A.α):
    ∃V,QuerySlice3443 A P q b n T row mx k W V:=by
  obtain ⟨V,hl,hb,hm⟩:=actual_marked_comprehension A P copiedPayloadD k (copiedEnv A q b n T row mx W)
  exact ⟨V,hl,hm,fun i hi=>(hb i hi).trans (copiedPayloadExact3443 A P _ _ _ _ _ _ _ _)⟩

include P in
theorem querySliceUnique3443(q b n T row mx k W U V:A.α)
    (hu:QuerySlice3443 A P q b n T row mx k W U)(hv:QuerySlice3443 A P q b n T row mx k W V):U=V:=
  markedReadbackUnique3428 A P k U V hu.1 hv.1 (fun i hi=>(hu.2.2 i hi).trans (hv.2.2 i hi).symm)

include P in
theorem querySliceEqual3443(q b n T row mx k G W V:A.α)
    (hlen:(M).length G=A.succ k)
    (hCells:∀i,ltP A i k→pairAtI M W (sCellAt M q b n T row (num M 1)
      (A.add (queryBase3431 A mx) i)) (if (M).bit i G then num M 1 else A.zero))
    (hv:QuerySlice3443 A P q b n T row mx k W V):V=G:=by
  apply markedReadbackUnique3428 A P k V G hv.1 hlen
  intro i hi
  have hp:=hCells i hi
  apply (hv.2.2 i hi).trans
  classical
  by_cases hg:(M).bit i G
  · rw [if_pos hg] at hp
    have hl:=tritLow3443 A P W _ true hp
    exact ⟨fun _=>hg,fun _=>hl.mpr rfl⟩
  · rw [if_neg hg] at hp
    have hl:=tritLow3443 A P W _ false hp
    simpa [hg] using hl

include P in
theorem countedQuerySlice3443(q b n T row s ip h0 h1 mx k G c r out W:A.α)
    (hf:CountFrame A P q b n T row s ip h0 h1 mx k G c r out W)
    (hr:leP A r mx)(hpay:leP A (A.add (queryBase3431 A mx) k) T)
    (hlen:(M).length G=A.succ k):
    ∃V,QuerySlice3443 A P q b n T row mx k W V∧V=G∧
      ∀U,QuerySlice3443 A P q b n T row mx k W U→U=G:=by
  obtain ⟨V,hv⟩:=actualQuerySlice3443 A P q b n T row mx k W
  have hCells:∀i,ltP A i k→pairAtI M W (sCellAt M q b n T row (num M 1)
    (A.add (queryBase3431 A mx) i)) (if (M).bit i G then num M 1 else A.zero):=by
    intro i hi
    have hb:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ (queryBase3431 A mx) hi)) hpay
    have hp:=(hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 _ hb
    rw [countRawPayload3439 A P mx k G c r i hr hi] at hp
    exact hp
  have he:=querySliceEqual3443 A P q b n T row mx k G W V hlen hCells hv
  exact ⟨V,hv,he,fun U hu=> (querySliceUnique3443 A P q b n T row mx k W U V hu hv).trans he⟩

-- Every independently decoded query slice at this count frame is literally
-- the original formula, so no care about equivalent encodings is needed.
include P in
theorem countedQueryVal3443(q b n T row s ip h0 h1 mx k G c r out W U a m:A.α)
    (hf:CountFrame A P q b n T row s ip h0 h1 mx k G c r out W)
    (hr:leP A r mx)(hpay:leP A (A.add (queryBase3431 A mx) k) T)
    (hlen:(M).length G=A.succ k)(hu:QuerySlice3443 A P q b n T row mx k W U):
    GlobalRawVerifier M U a m↔GlobalRawVerifier M G a m:=by
  obtain ⟨_,_,_,huniq⟩:=countedQuerySlice3443 A P q b n T row s ip h0 h1 mx k G c r out W hf hr hpay hlen
  rw [huniq U hu]

#print axioms actualQuerySlice3443
#print axioms querySliceUnique3443
#print axioms querySliceEqual3443
#print axioms countedQuerySlice3443
#print axioms countedQueryVal3443
end ATG.PAResearch.Z3443
