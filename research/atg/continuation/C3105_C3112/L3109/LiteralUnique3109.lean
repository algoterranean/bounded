import LiteralBounds3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3

-- The four physical bands are disjoint, and each possible internal
-- literal row has a unique native state and pair of heads.
include P in
theorem literalPhaseUnique3109(p s h p' s' h' row r0 j a cb lb rs:A.α)
    (g:literalPhaseRel3101 A P p s h row r0 j a cb lb rs)
    (g':literalPhaseRel3101 A P p' s' h' row r0 j a cb lb rs):
    p=p'∧s=s'∧h=h':=by
  let S:=litS3109 A P r0
  let E:=litE3109 A P r0 a
  let R:=litR3109 A P r0 a
  have hSE:leP A S E:=add_ge_left A _ _
  have hER:leP A E R:=add_ge_left A _ _
  have hSR:leP A S R:=le_trans A C _ _ _ hSE hER
  have getSign(p s h:A.α)(hg:literalPhaseRel3101 A P p s h row r0 j a cb lb rs)
      (hr:ltP A row S):phaseGraph3101 A p s h row r0 (A.succ j) cb A.zero (num M 1) (num M 4):=by
    rcases hg with hg|⟨k,hk,hg⟩|hg|⟨k,_,he,_,_⟩
    · exact hg
    · exact False.elim (lt_not_le A C _ _ hr (strokeRowBounds3109 A P _ _ _ _ _ _ _ _ _ hk hg).1)
    · exact False.elim (lt_not_le A C _ _ hr (le_trans A C _ _ _ hSE (phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg).1))
    · exact False.elim (lt_not_le A C _ _ hr (le_trans A C _ _ _ hSR (he.symm ▸ add_ge_left A _ _)))
  have getStroke(p s h:A.α)(hg:literalPhaseRel3101 A P p s h row r0 j a cb lb rs)
      (hr0:leP A S row)(hr1:ltP A row E):
      ∃k,leP A k a∧phaseGraph3101 A p s h row (A.add S (A.mul three k))
        (A.add (A.add (A.succ j) three) (A.mul three k)) lb k (num M 2) (num M 5):=by
    rcases hg with hg|⟨k,hk,hg⟩|hg|⟨k,_,he,_,_⟩
    · exact False.elim (lt_not_le A C _ _ (phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg).2 hr0)
    · exact ⟨k,hk,hg⟩
    · exact False.elim (lt_not_le A C _ _ hr1 (phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg).1)
    · exact False.elim (lt_not_le A C _ _ hr1 (le_trans A C _ _ _ hER (he.symm ▸ add_ge_left A _ _)))
  have getEnd(p s h:A.α)(hg:literalPhaseRel3101 A P p s h row r0 j a cb lb rs)
      (hr0:leP A E row)(hr1:ltP A row R):
      phaseGraph3101 A p s h row E (A.add (A.add (A.succ j) three) (A.mul three (A.succ a))) lb (A.succ a) (num M 2) (num M 5):=by
    rcases hg with hg|⟨k,hk,hg⟩|hg|⟨k,_,he,_,_⟩
    · exact False.elim (lt_not_le A C _ _ (phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg).2 (le_trans A C _ _ _ hSE hr0))
    · exact False.elim (lt_not_le A C _ _ (strokeRowBounds3109 A P _ _ _ _ _ _ _ _ _ hk hg).2 hr0)
    · exact hg
    · exact False.elim (lt_not_le A C _ _ hr1 (he.symm ▸ add_ge_left A _ _))
  have getRew(p s h:A.α)(hg:literalPhaseRel3101 A P p s h row r0 j a cb lb rs)
      (hr:leP A R row):∃k,A.add k p=a∧row=A.add R k∧
        h=A.add (A.add (A.add (A.succ j) three) (A.mul three (A.succ a))) three∧s=rs:=by
    rcases hg with hg|⟨k,hk,hg⟩|hg|hg
    · exact False.elim (lt_not_le A C _ _ (phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg).2 (le_trans A C _ _ _ hSR hr))
    · exact False.elim (lt_not_le A C _ _ (strokeRowBounds3109 A P _ _ _ _ _ _ _ _ _ hk hg).2 (le_trans A C _ _ _ hER hr))
    · exact False.elim (lt_not_le A C _ _ (phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg).2 hr)
    · exact hg
  by_cases hr:ltP A row S
  · exact phaseUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ _ (getSign p s h g hr) (getSign p' s' h' g' hr)
  · have hS:=not_lt_le A C _ _ hr
    by_cases he:ltP A row E
    · obtain ⟨k,_,hs⟩:=getStroke p s h g hS he
      obtain ⟨k',_,hs'⟩:=getStroke p' s' h' g' hS he
      exact strokePhaseUnique3109 A P p s h p' s' h' row r0 j a lb k k' hs hs'
    · have hE:=not_lt_le A C _ _ he
      by_cases hR:ltP A row R
      · exact phaseUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ _ (getEnd p s h g hE hR) (getEnd p' s' h' g' hE hR)
      · obtain ⟨k,hk,heq,hh,hs⟩:=getRew p s h g (not_lt_le A C _ _ hR)
        obtain ⟨k',hk',heq',hh',hs'⟩:=getRew p' s' h' g' (not_lt_le A C _ _ hR)
        have he:k=k':=add_cancel_left A C _ _ _ (heq.symm.trans heq')
        subst k'
        exact ⟨add_cancel_left A C _ _ _ (hk.trans hk'.symm),hs.trans hs'.symm,hh.trans hh'.symm⟩

#print axioms literalPhaseUnique3109
end ATG.PAResearch.L2781
