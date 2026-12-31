import SearchEqFormula3411
import SearchInitKeep3411
namespace ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3269
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C

include P in
theorem searchRowZero3411(q b n T e W V F:A.α)
    (hW:SearchPrefix3399 A P q b n T T e W F)(hV:SearchPrefix3399 A P q b n T T e V F):
    SearchSame3404 A P q b n T A.zero A.zero W V:=by
  have hz:leP A A.zero T:=zero_le A C _
  have hs:=hW.shape A.zero hz
  have ht:=hV.shape A.zero hz
  have h0:=(searchInitExact3411 A P q b n T e W F).mp hW.init
  have h0':=(searchInitExact3411 A P q b n T e V F).mp hV.init
  refine ⟨shapeHot3269 A P _ _ _ _ _ (zero_le A C _) (zero_le A C _) ht.1 hs.1 h0'.1 h0.1 rfl,
    shapeHot3269 A P _ _ _ _ _ (zero_le A C _) (zero_le A C _) ht.2.1 hs.2.1 h0'.2.1 h0.2.1 rfl,?_,?_,?_,?_⟩
  · intro j p hj hp
    have hJ:ltI M j (num M 2):=(strictPA3085 A P _ _).mpr hj
    obtain ⟨s,_,hst,hst'⟩:=(hs.2.2.1 j (lt_le A _ _ hj) hJ).1
    obtain ⟨s',_,hsz,hsz'⟩:=(ht.2.2.1 j (lt_le A _ _ hj) hJ).1
    have eq:A.zero=s:=(hst' _ hz).mp (h0.2.2.1 j (lt_le A _ _ hj) hJ).1
    have eq':A.zero=s':=(hsz' _ hz).mp (h0'.2.2.1 j (lt_le A _ _ hj) hJ).1
    rw [←eq] at hst'
    rw [←eq'] at hsz'
    exact (hsz' p hp).trans (hst' p hp).symm
  · intro j p hj hp
    have hJ:ltI M j (num M 2):=(strictPA3085 A P _ _).mpr hj
    exact pairBits3269 A P V W _ _ A.zero
      ((h0'.2.2.1 j (lt_le A _ _ hj) hJ).2 p hp)
      ((h0.2.2.1 j (lt_le A _ _ hj) hJ).2 p hp)
  · intro j hj
    obtain ⟨lW,_,hlW,hotW,tailW⟩:=hs.2.2.2
    obtain ⟨lV,_,hlV,hotV,tailV⟩:=ht.2.2.2
    have eW:A.zero=lW:=(hotW _ hz).mp h0.2.2.2
    have eV:A.zero=lV:=(hotV _ hz).mp h0'.2.2.2
    subst lW;subst lV
    exact (hotV j hj).trans (hotW j hj).symm
  · intro j hj
    obtain ⟨lW,_,hlW,hotW,tailW⟩:=hs.2.2.2
    obtain ⟨lV,_,hlV,hotV,tailV⟩:=ht.2.2.2
    have eW:A.zero=lW:=(hotW _ hz).mp h0.2.2.2
    have eV:A.zero=lV:=(hotV _ hz).mp h0'.2.2.2
    subst lW;subst lV
    exact ⟨fun h=>False.elim (tailV j hj (zero_le A C _) h),fun h=>False.elim (tailW j hj (zero_le A C _) h)⟩

include P in
theorem searchPrefixRank3411(q b n T e W F:A.α)
    (h:SearchPrefix3399 A P q b n T T e W F):RankLocal3229 A P q b W:=by
  have hStatic:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else W) (staticFormula .search):=h.static
  have hR:=hStatic.1
  rw [renameSformula_eval] at hR
  exact (rankExact3229 A P q b W).mp hR

-- Actual literal PA induction, not induction over arbitrary external
-- predicates. All relevant field bits at every same-horizon row agree.
include P in
theorem searchTraceUnique3411(q b n T e W V F:A.α)
    (hW:SearchPrefix3399 A P q b n T T e W F)(hV:SearchPrefix3399 A P q b n T T e V F):
    ∀i,leP A i T→SearchSame3404 A P q b n T i i W V:=by
  have hRW:=searchPrefixRank3411 A P q b n T e W F hW
  have hRV:=searchPrefixRank3411 A P q b n T e V F hV
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then V else W
  have env(i:A.α):Arithmetic.push i ρ=searchEqEnv3411 A i q b n T V W:=by
    funext j;rcases j with _|_|_|_|_|_|j<;>rfl
  have hb:feval X (Arithmetic.push A.zero ρ) searchBoundEqD3411:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e searchBoundEqD3411) (env A.zero))
    exact (searchBoundEqExact3411 A P _ _ _ _ _ _ _).mpr (fun _=>searchRowZero3411 A P q b n T e W V F hW hV)
  have hs(i:A.α)(hh:feval X (Arithmetic.push i ρ) searchBoundEqD3411):
      feval X (Arithmetic.push (A.succ i) ρ) searchBoundEqD3411:=by
    have hh':=Eq.mp (congrArg (fun e:A.Env=>feval X e searchBoundEqD3411) (env i)) hh
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e searchBoundEqD3411) (env (A.succ i)))
    apply (searchBoundEqExact3411 A P _ _ _ _ _ _ _).mpr
    intro hi
    have hi':ltP A i T:=(succ_le_lt A C _ _).mp hi
    have hile:leP A i T:=lt_le A _ _ hi'
    have hn:leP A (sc M i) T:=by rwa [scEq3005 A P]
    rw [←scEq3005 A P]
    exact searchStepUnique3411 A P q b n T i e W V F
      ((searchBoundEqExact3411 A P _ _ _ _ _ _ _).mp hh' hile) hRW hRV
      (hW.shape i hile) (hV.shape i hile) (hW.shape _ hn) (hV.shape _ hn) (hW.step i hi') (hV.step i hi')
  intro i hi
  have hh:=expanded_induction A C searchBoundEqD3411 ρ hb hs i
  exact (searchBoundEqExact3411 A P _ _ _ _ _ _ _).mp
    (Eq.mp (congrArg (fun e:A.Env=>feval X e searchBoundEqD3411) (env i)) hh) hi

#print axioms searchRowZero3411
#print axioms searchPrefixRank3411
#print axioms searchTraceUnique3411
end ATG.PAResearch.Z3411
