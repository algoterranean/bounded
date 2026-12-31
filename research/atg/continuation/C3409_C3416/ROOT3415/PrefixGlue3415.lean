import SearchFreeze3404
import SearchInitial3403
namespace ATG.PAResearch.ROOT3415
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.Z3403
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def PatchResult3415(q b n T i e W F:A.α):Prop:=
  ∃V,(M).length V=sc M (searchArea3399 A P q b n T)∧
    SearchKeep3404 A P q b n T (A.succ i) W V∧
    sShape M q b n T (A.succ i) V∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (staticFormula .search)∧
    sStep M q b n T i e V F

def LiveProvider3415(q b n T e F:A.α):Prop:=
  ∀i W s,SearchPrefix3399 A P q b n T i e W F→ltP A i T→
    ltP A s q→(M).bit (sStateAt M q b n T i s) W→PatchResult3415 A P q b n T i e W F

-- Terminal branch supplied by the checked actual freeze; only the live
-- construction remains to be inserted, not another terminal assumption.
include P in
theorem patchByState3415(q b n T i e W F:A.α)
    (h:SearchPrefix3399 A P q b n T i e W F)(hi:ltP A i T)
    (live:LiveProvider3415 A P q b n T e F):PatchResult3415 A P q b n T i e W F:=by
  obtain ⟨s,hs,hstate⟩:=(h.shape i (le_refl A C _)).1
  have hb:(M).bit (sStateAt M q b n T i s) W:=(hstate s hs).mpr rfl
  rcases le_total A C q s with hTerm|hSL
  · exact searchFreeze3404 A P q b n T i e W F s h hi hs hTerm hb
  · rcases (le_lt_or_eq A C s q).mp hSL with hLive|he
    · exact live i W s h hi hLive hb
    · have hTerm:leP A q s:=by rw [he];exact le_refl A C _
      exact searchFreeze3404 A P q b n T i e W F s h hi hs hTerm hb

-- The only transports demanded here are the exact old step and old init
-- under row retention. All old shapes, bounds, marker and prefix induction
-- are derived here from prior checked literal physical grid operations.
def InitTransport3415(q b n T e F:A.α):Prop:=
  ∀target W V,SearchKeep3404 A P q b n T target W V→A.zero≠target→
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0)→
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (dynInitial .search 0)
def StepTransport3415(q b n T e F:A.α):Prop:=
  ∀target W V i,SearchKeep3404 A P q b n T target W V→ltP A i T→
    i≠target→A.succ i≠target→sStep M q b n T i e W F→sStep M q b n T i e V F

include P in
theorem prefixFromPatch3415(q b n T i e W F:A.α)
    (h:SearchPrefix3399 A P q b n T i e W F)(hi:ltP A i T)
    (hp:PatchResult3415 A P q b n T i e W F)
    (initKeep:InitTransport3415 A P q b n T e F)
    (stepKeep:StepTransport3415 A P q b n T e F):
    ∃V,SearchPrefix3399 A P q b n T (A.succ i) e V F:=by
  obtain ⟨V,hLen,K,hShape,hStatic,hStep⟩:=hp
  have hMark:(M).bit (searchArea3399 A P q b n T) V:=actual_last_bit A P _ _ (by rw [←scEq3005 A P];exact hLen)
  have hz:A.zero≠A.succ i:=fun hz=>(C).noZero i hz.symm
  refine ⟨V,hStatic,h.lenF,h.markF,hLen,hMark,initKeep _ _ _ K hz h.init,?_,?_⟩
  · intro j hj
    rcases (le_succ_cases A C _ _).mp hj with hj'|rfl
    · have hne:j≠A.succ i:=by
        intro he
        exact lt_not_le A C _ _ (lt_self_succ A C i) (he ▸ hj')
      have hJT:leP A j T:=le_trans A C _ _ _ hj' (lt_le A _ _ hi)
      exact searchShapeKeep3404 A P q b n T j j W V (h.shape j hj') (le_refl A C _)
        (searchSame3404 A P q b n T j j W V (fun off hoff=>K.row j off hJT hne hoff))
    · exact hShape
  · intro j hj
    rcases (lt_succ_cases A C _ _).mp hj with hj'|rfl
    · have hJT:ltP A j T:=lt_le_trans A C _ _ _ hj' (lt_le A _ _ hi)
      have hne:j≠A.succ i:=by
        intro he
        exact lt_not_le A C _ _ (lt_self_succ A C i) (he ▸ lt_le A _ _ hj')
      have hne':A.succ j≠A.succ i:=by
        intro he
        have he':j=i:=(C).inj _ _ he
        exact lt_irrefl A C i (he' ▸ hj')
      exact stepKeep _ _ _ _ K hJT hne hne' (h.step j hj')
    · exact hStep

include P in
theorem actualSearchBody3415(q b n T e R F:A.α)
    (hStatic:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e R F) (staticFormula .search))
    (hF:(M).length F=sc M n)(hmF:(M).bit n F)
    (live:LiveProvider3415 A P q b n T e F)
    (initKeep:InitTransport3415 A P q b n T e F)
    (stepKeep:StepTransport3415 A P q b n T e F):
    ∃W,Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search):=by
  have start:=actualSearchInitialGrid3403 A P q b n T e R F hStatic hF hmF
  have adv(k W:A.α)(hk:ltP A k T)(h:SearchPrefix3399 A P q b n T k e W F):
      ∃V,SearchPrefix3399 A P q b n T (A.succ k) e V F:=
    prefixFromPatch3415 A P q b n T k e W F h hk (patchByState3415 A P q b n T k e W F h hk live) initKeep stepKeep
  obtain ⟨W,hW⟩:=searchPrefixTotal3399 A P q b n T e F start adv
  exact ⟨W,searchPrefixFull3399 A P q b n T e W F hW⟩

#print axioms patchByState3415
#print axioms prefixFromPatch3415
#print axioms actualSearchBody3415
end ATG.PAResearch.ROOT3415
