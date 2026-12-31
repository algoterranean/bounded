import WidthMeta3401
namespace ATG.PAResearch.ROOT3423
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.A3401 ATG.PAResearch.NativeDynamic2957
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- A block of consecutive occurrences of the actual stroke token.
def StrokeBlock (σ:A.α→Prop)(start len:A.α):Prop:=
  ∀j,ltP A j len→σ (A.add start j)
def EndingRun (σ:A.α→Prop)(k run:A.α):Prop:=
  (∃s,A.add s run=k∧StrokeBlock A σ s run)∧
  ∀s l,A.add s l=k→StrokeBlock A σ s l→leP A l run
def MaxRun (σ:A.α→Prop)(k mx:A.α):Prop:=
  (∃s,leP A (A.add s mx) k∧StrokeBlock A σ s mx)∧
  ∀s l,leP A (A.add s l) k→StrokeBlock A σ s l→leP A l mx

include P in
theorem blockZero3423(σ:A.α→Prop)(s:A.α):StrokeBlock A σ s A.zero:=by
  intro j hj;exact False.elim (not_lt_zero A C _ hj)
include P in
theorem maxRunBase3423(σ:A.α→Prop):EndingRun A σ A.zero A.zero∧MaxRun A σ A.zero A.zero:=by
  have hb:StrokeBlock A σ A.zero A.zero:=blockZero3423 A P σ _
  refine ⟨⟨⟨A.zero,(C).add0 _,hb⟩,?_⟩,⟨⟨A.zero,by rw [(C).add0];exact le_refl A C _,hb⟩,?_⟩⟩
  · intro s l he _
    rw [←he];exact add_ge_right A C _ _
  · intro s l he _
    exact le_trans A C _ _ _ (add_ge_right A C _ _) he

include P in
theorem blockSucc3423(σ:A.α→Prop)(s l:A.α):
    StrokeBlock A σ s (A.succ l)↔StrokeBlock A σ s l∧σ (A.add s l):=by
  constructor
  · intro h
    exact ⟨fun j hj=>h j (lt_le_trans A C _ _ _ hj (lt_le A _ _ (lt_self_succ A C l))),
      h l (lt_self_succ A C _)⟩
  · rintro ⟨hb,hend⟩ j hj
    rcases (lt_succ_cases A C _ _).mp hj with hj'|rfl
    · exact hb j hj'
    · exact hend

include P in
theorem endingRunStroke3423(σ:A.α→Prop)(k run:A.α)
    (h:EndingRun A σ k run)(hs:σ k):EndingRun A σ (A.succ k) (A.succ run):=by
  obtain ⟨⟨s,he,hb⟩,hmax⟩:=h
  refine ⟨⟨s,by rw [(C).addS,he],(blockSucc3423 A P σ s run).mpr ⟨hb,he.symm ▸ hs⟩⟩,?_⟩
  intro j l hEnd hBlock
  rcases zero_or_succ A C l with hl|⟨l',hl⟩
  · subst l;exact zero_le A C _
  · subst l
    rw [(C).addS] at hEnd
    have he':A.add j l'=k:=(C).inj _ _ hEnd
    have hh:=hmax j l' he' ((blockSucc3423 A P σ j l').mp hBlock).1
    exact (succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr hh)

include P in
theorem endingRunOther3423(σ:A.α→Prop)(k:A.α)
    (hs:¬σ k):EndingRun A σ (A.succ k) A.zero:=by
  refine ⟨⟨A.succ k,(C).add0 _,blockZero3423 A P σ _⟩,?_⟩
  intro j l hEnd hBlock
  rcases zero_or_succ A C l with hl|⟨l',hl⟩
  · subst l;exact le_refl A C _
  · subst l;rw [(C).addS] at hEnd
    have he':A.add j l'=k:=(C).inj _ _ hEnd
    have hh:=((blockSucc3423 A P σ j l').mp hBlock).2
    rw [he'] at hh
    exact False.elim (hs hh)

include P in
theorem endingLeMax3423(σ:A.α→Prop)(k run mx:A.α)
    (hR:EndingRun A σ k run)(hM:MaxRun A σ k mx):leP A run mx:=by
  obtain ⟨s,he,hb⟩:=hR.1
  exact hM.2 s run (by rw [he];exact le_refl A C _) hb

-- In the actual stroke branch maxStep is max(old max, new suffix).
include P in
theorem maxRunStroke3423(σ:A.α→Prop)(k run mx:A.α)
    (hR:EndingRun A σ k run)(hM:MaxRun A σ k mx)(ht:σ k):
    MaxRun A σ (A.succ k) (maxStep A run mx):=by
  have hnew:=endingRunStroke3423 A P σ k run hR ht
  have hgrow:=widthMaxGrow A P run mx (endingLeMax3423 A P σ k run mx hR hM)
  refine ⟨?_,?_⟩
  · unfold maxStep
    split
    · obtain ⟨s,he,hb⟩:=hM.1
      exact ⟨s,le_trans A C _ _ _ he (lt_le A _ _ (lt_self_succ A C _)),hb⟩
    · obtain ⟨s,he,hb⟩:=hnew.1
      exact ⟨s,by rw [he];exact le_refl A C _,hb⟩
  · intro s len he hb
    rcases (le_succ_cases A C _ _).mp he with hbefore|hend
    · exact le_trans A C _ _ _ (hM.2 s len hbefore hb) hgrow.2
    · exact le_trans A C _ _ _ (hnew.2 s len hend hb) hgrow.1

include P in
theorem maxRunOther3423(σ:A.α→Prop)(k mx:A.α)
    (hM:MaxRun A σ k mx)(ht:¬σ k):MaxRun A σ (A.succ k) mx:=by
  have hnew:=endingRunOther3423 A P σ k ht
  obtain ⟨s,he,hb⟩:=hM.1
  refine ⟨⟨s,le_trans A C _ _ _ he (lt_le A _ _ (lt_self_succ A C _)),hb⟩,?_⟩
  intro s len he hb
  rcases (le_succ_cases A C _ _).mp he with hbefore|hend
  · exact hM.2 s len hbefore hb
  · exact le_trans A C _ _ _ (hnew.2 s len hend hb) (zero_le A C _)

include P in
theorem runPrefixBound3423(σ:A.α→Prop)(k run mx:A.α)
    (hR:EndingRun A σ k run)(hM:MaxRun A σ k mx):leP A run mx∧leP A mx k:=by
  obtain ⟨s,he,_⟩:=hM.1
  exact ⟨endingLeMax3423 A P σ k run mx hR hM,le_trans A C _ _ _ (add_ge_right A C _ _) he⟩

#print axioms blockZero3423
#print axioms maxRunBase3423
#print axioms blockSucc3423
#print axioms endingRunStroke3423
#print axioms endingRunOther3423
#print axioms endingLeMax3423
#print axioms maxRunStroke3423
#print axioms maxRunOther3423
#print axioms runPrefixBound3423
end ATG.PAResearch.ROOT3423
