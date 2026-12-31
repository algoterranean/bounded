import FiniteRank3346
import FiniteFormula2981
namespace ATG.PAResearch.L3362
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- External finite extraction of an arbitrary actual PA rank row.
-- No assumption that whole actual history W is standard/finite.
noncomputable def standardRankRow3362(W:A.α)(b z:Nat):List Bool:=
  List.ofFn fun j:Fin b => @decide (rankBit3229 A P W (num M b) (num M z) (num M j.val)) (Classical.propDecidable _)

theorem standardRankLen3362(W:A.α)(b z:Nat):(standardRankRow3362 A P W b z).length=b:=by
  simp [standardRankRow3362]

theorem standardRankGet3362(W:A.α)(b z j:Nat)(hj:j<b):
    ((standardRankRow3362 A P W b z).getD j false=true)↔rankBit3229 A P W (num M b) (num M z) (num M j):=by
  classical
  unfold standardRankRow3362
  simp [List.getD_eq_getElem?_getD,hj]

theorem numLt3362(a b:Nat)(h:a<b):ltP A (num M a) (num M b):=by
  have h':leP A (num M (a+1)) (num M b):=numMono2965 A P _ _ (by omega)
  rw [numSucc2973 A P] at h'
  exact (succ_le_lt A C _ _).mp h'

-- Translate the actual arbitrary-model binary-increment pivot into
-- standard finite row bits at fixed exterior b and ordinal z.
include P in
theorem standardRankStep3362(W:A.α)(b z:Nat)
    (hPivot:∃p,ltP A p (num M b)∧
      ¬rankBit3229 A P W (num M b) (num M z) p∧
      rankBit3229 A P W (num M b) (A.succ (num M z)) p∧
      (∀j,ltP A j (num M b)→ltP A j p→
        (rankBit3229 A P W (num M b) (num M z) j↔rankBit3229 A P W (num M b) (A.succ (num M z)) j))∧
      (∀j,ltP A j (num M b)→ltP A p j→
        rankBit3229 A P W (num M b) (num M z) j∧
        ¬rankBit3229 A P W (num M b) (A.succ (num M z)) j)):
    beValue (standardRankRow3362 A P W b (z+1))=beValue (standardRankRow3362 A P W b z)+1:=by
  obtain ⟨p,hp,h0,h1,hpre,hpost⟩:=hPivot
  obtain ⟨k,hk,he⟩:=finiteIndex2973 A P p b (lt_le A _ _ hp)
  have hkb:k<b:=Nat.lt_of_le_of_ne hk (fun h=>((strictPA3085 A P _ _).mpr hp).2 (he.trans (congrArg (num M) h)))
  subst p
  rw [←numSucc2973 A P] at h1 hpre hpost
  apply (increment_iff_pivot (by simp [standardRankLen3362 A P])).mp
  refine ⟨k,?_,?_,?_,?_,?_⟩
  · rwa [standardRankLen3362 A P]
  · apply Bool.eq_false_iff.mpr
    exact fun hh=>h0 ((standardRankGet3362 A P W b z k hkb).mp hh)
  · exact (standardRankGet3362 A P W b (z+1) k hkb).mpr h1
  · intro j hj
    have hlj:j<b:=lt_trans hj hkb
    apply Bool.eq_iff_iff.mpr
    exact (standardRankGet3362 A P W b z j hlj).trans
      ((hpre (num M j) (numLt3362 A P j b hlj) (numLt3362 A P j k hj)).trans
        (standardRankGet3362 A P W b (z+1) j hlj).symm)
  · intro j hj hjb
    rw [standardRankLen3362 A P] at hjb
    obtain ⟨ht,hf⟩:=hpost (num M j) (numLt3362 A P j b hjb) (numLt3362 A P k j hj)
    exact ⟨(standardRankGet3362 A P W b z j hjb).mpr ht,
      Bool.eq_false_iff.mpr (fun h=>hf ((standardRankGet3362 A P W b (z+1) j hjb).mp h))⟩
-- Standard exterior rank ordinal calibrated within arbitrary W.
-- This induction is over fixed standard q only, not internal q.
include P in
theorem standardRankValue3362(W:A.α)(q b z:Nat)(hz:z≤q+1)
    (hRank:RankLocal3229 A P (num M q) (num M b) W):
    beValue (standardRankRow3362 A P W b z)=z:=by
  induction z with
  | zero=>
    have he:standardRankRow3362 A P W b 0=List.replicate (standardRankRow3362 A P W b 0).length false:=by
      apply replicate_of_all
      intro j hj
      rw [standardRankLen3362 A P] at hj
      apply Bool.eq_false_iff.mpr
      intro ht
      have ht':= (standardRankGet3362 A P W b 0 j hj).mp ht
      unfold rankBit3229 at ht'
      change (M).bit (A.add (A.mul A.zero (num M b)) (num M j)) W at ht'
      rw [zero_mul A C,zero_add A C] at ht'
      exact (hRank.2.2.1 (num M j) (numLt3362 A P j b hj)) ht'
    rw [he,value_false]
  | succ z ih=>
    have hz':z≤q+1:=by omega
    have hlt:ltP A (num M z) (A.succ (num M q)):=by
      rw [←numSucc2973 A P];exact numLt3362 A P z (q+1) (by omega)
    rw [standardRankStep3362 A P W b z (hRank.2.2.2.2 _ hlt),ih hz']
#print axioms standardRankValue3362
#print axioms standardRankGet3362
#print axioms standardRankStep3362
end ATG.PAResearch.L3362
