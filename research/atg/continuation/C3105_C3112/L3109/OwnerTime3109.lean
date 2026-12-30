import LiteralBounds3109
import LiteralOwner3109
import ClauseLength3109
import ParserTimeBound3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3

noncomputable def literalNext3109(start i a:A.α):A.α:=A.succ (A.add start (literalEnd3093 A i a))
include P in
theorem literalNextExact3109(start i a:A.α):
    literalNext3109 A start i a=A.succ (A.add (A.succ (A.add start i)) (A.succ a)):=by
  unfold literalNext3109 literalEnd3093
  rw [←add_assoc A C,succ_add A C,←(C).addS]
  simp only [(C).addS]

include P in
theorem addThree3109(z:A.α):A.add z three=sc M (sc M (sc M z)):=by
  rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl,(C).addS,(C).addS,(C).addS,(C).add0]
  simp only [scEq3005 A P]

include P in
theorem literalTimeSpan3109(F N start L i a pol u v:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlit:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    leP A (literalNext3109 A start i a) N∧
      litFinish3109 A P (parserTime3093 A P u v (A.add start i)) a=parserTime3093 A P u v (literalNext3109 A start i a):=by
  obtain ⟨hn,_⟩:=literalCount3093 A P F N start L i a pol u v hc hlit
  rw [literalNextExact3109 A P]
  refine ⟨hn,?_⟩
  have he:=literalChrono3093 A P F N start L i a pol u v hc hlit
  unfold litFinish3109 litR3109 litE3109 litS3109
  rw [addThree3109 A P,addThree3109 A P]
  exact he.symm

include P in
theorem parserTimeMono3109(F N u v t t':A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (ht:leP A t t')(ht':leP A t' N):
    leP A (parserTime3093 A P u v t) (parserTime3093 A P u v t'):=by
  rcases (le_lt_or_eq A C _ _).mp ht with h|rfl
  · exact lt_le A _ _ (parserTimesOrdered3093 A P F N u v t t' hc h ht')
  · exact le_refl A C _

include P in
theorem literalNextInClause3109(F N start L i a pol:A.α)
    (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    leP A (literalNext3109 A start i a) (A.add start L):=by
  have he:=rawLiteralEnd3093 A P _ _ _ _ h
  have hlt:ltP A (literalEnd3093 A i a) L:=(strictPA3085 A P _ _).mp he.1
  exact (succ_le_lt A C _ _).mpr (add_lt_mono_left A C _ _ start hlt)

include P in
theorem literalTokenInClause3109(F N start L i a pol:A.α)
    (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    leP A start (A.add start i)∧ltP A (A.add start i) (A.add start L):=by
  have hi:strict M i L:=by rcases h.1 with h|h;exact h.2.1;exact h.2.1
  exact ⟨add_ge_left A _ _,add_lt_mono_left A C _ _ start ((strictPA3085 A P _ _).mp hi)⟩

-- Distinct actual raw literal owners have disjoint half-open token
-- intervals, hence disjoint physical time intervals by exact τ.
include P in
theorem literalTokenOrder3109(F N start L i a pol start' L' i' a' pol':A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hc':ClauseGrammarI M L' (RawWindowCode M (GlobalRawCode M F N) start' L'))
    (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (h':RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start' L') i' a' pol')
    (ht:ltP A (A.add start i) (A.add start' i')):
    leP A (literalNext3109 A start i a) (A.add start' i'):=by
  rcases trichotomy A C start start' with hlt|he|hgt
  · have hb:=clauseDisjoint3093 A P _ _ _ _ _ hc hc' hlt
    exact le_trans A C _ _ _ (literalNextInClause3109 A P F N start L i a pol h)
      (le_trans A C _ _ _ hb (add_ge_left A _ _))
  · subst start'
    have he:=clauseLengthUnique3109 A P _ _ _ _ hc hc'
    subst L'
    have hi:=add_lt_cancel_left A C _ _ start ht
    have hdis:=literalDisjoint3093 A P _ _ _ _ _ _ _ hc.1.2.2 h h' hi
    exact (succ_le_lt A C _ _).mpr (add_lt_mono_left A C _ _ start hdis)
  · have hb:=clauseDisjoint3093 A P _ _ _ _ _ hc' hc hgt
    have hspan:=literalTokenInClause3109 A P F N start' L' i' a' pol' h'
    have hbad:ltP A (A.add start' i') (A.add start i):=lt_le_trans A C _ _ _ hspan.2 (le_trans A C _ _ _ hb (add_ge_left A _ _))
    exact False.elim (lt_not_le A C _ _ hbad (lt_le A _ _ ht))

#print axioms literalNextExact3109
#print axioms literalTimeSpan3109
#print axioms parserTimeMono3109
#print axioms literalTokenOrder3109
end ATG.PAResearch.L2781
