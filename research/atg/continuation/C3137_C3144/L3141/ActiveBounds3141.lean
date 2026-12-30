import FailurePrefix3133
import LiteralRowRun3133
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "τ" => parserTime3093 A P
local notation "three" => num M 3

include P in
theorem clauseEndBound3141(F N start L:A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)):
    leP A (A.add start L) N:=by
  obtain ⟨ep,he,_,hclose,_⟩:=hc.2
  have hep:A.succ ep=L:=by rw [←scEq3005 A P];exact he
  rw [←hep,(C).addS]
  exact (succ_le_lt A C _ _).mpr ((strictPA3085 A P _ _).mp hclose.2.1)

include P in
theorem activeClauseStart3141(F N u v row bad B start L:A.α)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlo:leP A (τ u v start) row)(hhi:ltP A row (τ u v (A.add bad B))):
    leP A start bad:=by
  apply not_lt_le A C
  intro hlt
  have hd:=clauseDisjoint3093 A P _ _ _ _ _ hb hc hlt
  have hm:=parserTimeMono3109 A P F N u v _ _ hcount hd
    (le_trans A C _ _ _ (add_ge_left A _ _) (clauseEndBound3141 A P F N start L hc))
  exact lt_not_le A C _ _ hhi (le_trans A C _ _ _ hm hlo)

include P in
theorem activeLiteralEnd3141(F N u v bad B ep start L i a pol:A.α)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)
    (hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hs:leP A start bad):
    ltP A (τ u v (literalNext3109 A start i a)) (τ u v (A.add bad B)):=by
  have hn:=clauseEndBound3141 A P F N bad B hb
  apply parserTimesOrdered3093 A P F N u v _ _ hcount _ hn
  rcases (le_lt_or_eq A C _ _).mp hs with hlt|he
  · have hsep:=clauseDisjoint3093 A P _ _ _ _ _ hc hb hlt
    have hbpos:ltP A bad (A.add bad B):=by rw [←hep,(C).addS];exact (lt_succ_le A C _ _).mpr (add_ge_left A _ _)
    exact le_lt_trans A C _ _ _ (le_trans A C _ _ _ (literalNextInClause3109 A P F N start L i a pol hl) hsep) hbpos
  · subst start
    have he:=clauseLengthUnique3109 A P _ _ _ _ hc hb
    subst L
    have hinside:ltP A (literalEnd3093 A i a) ep:=(literalInside3125 A P _ B ep i a pol hb hep hclose hl).2
    have hnext:leP A (literalNext3109 A bad i a) (A.add bad ep):=by
      unfold literalNext3109
      rw [←(C).addS]
      exact add_mono_left A C _ _ bad ((succ_le_lt A C _ _).mpr hinside)
    rw [←hep,(C).addS]
    exact le_lt_trans A C _ _ _ hnext (lt_self_succ A C _)

include P in
theorem activeOpenEnd3141(F N u v bad B ep start L:A.α)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)
    (hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hs:leP A start bad):
    ltP A (τ u v (A.succ start)) (τ u v (A.add bad B)):=by
  have hn:=clauseEndBound3141 A P F N bad B hb
  apply parserTimesOrdered3093 A P F N u v _ _ hcount _ hn
  rcases (le_lt_or_eq A C _ _).mp hs with hlt|he
  · have hbad:ltP A bad (A.add bad B):=by rw [←hep,(C).addS];exact (lt_succ_le A C _ _).mpr (add_ge_left A _ _)
    exact le_lt_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hlt) hbad
  · subst start
    obtain ⟨e,he,ho,_,_⟩:=hb.2
    have he':A.succ e=B:=by rw [←scEq3005 A P];exact he
    have hep':e=ep:=(C).inj _ _ (he'.trans hep.symm)
    subst e
    have hne:ep≠A.zero:=by
      intro hh
      rw [hh] at hclose
      exact (C).noZero _ (hb.1.2.2 _ _ _ hclose ho)
    have hepos:ltP A A.zero ep:=(zero_or_pos A C ep).resolve_left hne
    rw [←hep,(C).addS]
    exact (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr (by
      have hh:=add_lt_mono_left A C _ _ bad hepos
      rw [(C).add0] at hh;exact hh))

#print axioms clauseEndBound3141
#print axioms activeClauseStart3141
#print axioms activeLiteralEnd3141
#print axioms activeOpenEnd3141
end ATG.PAResearch.L2781
