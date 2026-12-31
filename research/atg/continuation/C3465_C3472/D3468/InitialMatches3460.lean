import InitRewind3460
import GridRead3452
import InitialGrid3253
namespace ATG.PAResearch.D3460
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3401 ATG.PAResearch.L3253 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem initTapeBeyond3460(query:A.α→A.α)(k:Nat)(p:A.α)(hp:leP A (num M k) p):
    initTape3452 A P query k A.zero p=A.zero:=by
  induction k with
  | zero=>simp [initTape3452]
  | succ k ih=>
    have hn:p≠num M k:=by
      intro he
      have hle:leP A (num M (k+1)) (num M k):=he ▸ hp
      rw [numSucc2973 A P k] at hle
      exact (lt_not_le A C _ _ (lt_self_succ A C _)) hle
    have hle:leP A (num M k) p:=le_trans A C _ _ _ (numMono2965 A P k (k+1) (by omega)) hp
    simp [initTape3452,hn,ih hle]

include P in
theorem initialGridPos3460(j p:Nat):
    gridPos3452 A P A.zero j p=num M (1+3*j+p):=by
  unfold gridPos3452
  rw [(C).mul0]
  rw [show A.succ A.zero=num M 1 from (numSucc2973 A P 0).symm]
  rw [←numAdd2973 A P,←Nat.add_assoc]
include P in
theorem initialGridEnd3460:gridEnd3452 A P (num M 1)=num M 16:=by
  unfold gridEnd3452
  rw [←numMul2981 A P,←numSucc2973 A P 15]
theorem initGridDigits3460(j:Nat)(hj:j<5):
    initWrite3444 (1+3*j)=0∧initWrite3444 (1+3*j+1)=0∧initWrite3444 (1+3*j+2)=1:=by
  interval_cases j <;> decide

-- Actual initialized physical grid is exactly one source column of the
-- original historical decision history at its true initial row.
include P in
theorem initMatches3460(q b n T e W F:A.α)(query:A.α→A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .decision 0)):
    GridMatches3452 A P q b n T A.zero W (num M 1) (initTape3452 A P query 17 A.zero):=by
  obtain ⟨_,_,hInit⟩:=(initialExact3029 M q b n T e W F).mp h
  refine ⟨?_,?_,?_,?_⟩
  · exact initTapeAt3460 A P query 17 0 (by decide)
  · rw [initialGridEnd3460 A P]
    exact initTapeAt3460 A P query 17 16 (by decide)
  · intro c j hc hj
    have hc0:c=A.zero:=by
      have hc':leP A c A.zero:=by
        rw [numSucc2973 A P 0] at hc
        exact (lt_succ_le A C _ _).mp hc
      rcases (le_lt_or_eq A C _ _).mp hc' with hlt|he
      · exact False.elim (not_lt_zero A C _ hlt)
      · exact he
    subst c
    have hj':ltP A (num M j) (num M 5):=by
      rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    obtain ⟨hhead,hcell⟩:=hInit (num M j) (lt_le A _ _ hj') ((strictPA3085 A P _ _).mpr hj')
    have hblank:=hcell A.zero (zero_le A C _)
    have hne:∀x y:Nat,x≠y→num M x≠num M y:=fun x y hn he=>hn (numInj2981 A P he)
    have hb:¬(M).bit (cellAtI M q b n T A.zero (num M j) A.zero) W∧¬(M).bit (sc M (cellAtI M q b n T A.zero (num M j) A.zero)) W:=by
      rcases hblank with ⟨_,h0,h1⟩|⟨he,_,_⟩|⟨he,_,_⟩
      · exact ⟨h0,h1⟩
      · rw [←show num M 1=(M).one from zero_add A C _] at he
        exact False.elim (hne 0 1 (by decide) he)
      · exact False.elim (hne 0 2 (by decide) he)
    obtain ⟨w0,w1,w2⟩:=initGridDigits3460 j hj
    rw [initialGridPos3460 A P,initialGridPos3460 A P,initialGridPos3460 A P]
    rw [show 1+3*j+0=1+3*j by omega]
    rw [initTapeAt3460 A P query 17 _ (by omega),initTapeAt3460 A P query 17 _ (by omega),initTapeAt3460 A P query 17 _ (by omega),w0,w1,w2]
    change (M).bit (headAtI M q b n T A.zero (num M j) A.zero) W at hhead
    simp [bitTrit3452,hb.1,hb.2,hhead,show num M 0=A.zero by rfl]
  · intro p hp
    rw [initialGridEnd3460 A P] at hp
    apply initTapeBeyond3460 A P query 17 p
    rw [numSucc2973 A P 16]
    exact (succ_le_lt A C _ _).mpr hp
#print axioms initTapeBeyond3460
#print axioms initialGridPos3460
#print axioms initialGridEnd3460
#print axioms initGridDigits3460
#print axioms initMatches3460
end ATG.PAResearch.D3460
