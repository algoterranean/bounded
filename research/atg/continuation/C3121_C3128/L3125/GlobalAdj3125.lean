import ClauseAdj3125
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "one" => oneA A

-- A global well-formed source has a clause starting at zero if nonempty.
include P in
theorem firstClause3125(F N:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)(hn:N≠A.zero):
    ∃L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) A.zero L)∧
      leP A L N:=by
  obtain ⟨start,L,_,hst,_,hend,hc⟩:=hg.2 A.zero ((strictPA3085 A P _ _).mpr ((zero_or_pos A C N).resolve_left hn))
  have he:start=A.zero:=by
    rcases (le_lt_or_eq A C _ _).mp hst with h|h
    · exact False.elim (not_lt_zero A C _ h)
    · exact h
  subst start
  change leP A (A.add A.zero L) N at hend
  rw [zero_add A C] at hend
  exact ⟨L,hc,hend⟩

-- Complete clause end is exactly the next clause's start unless EOF.
include P in
theorem nextClause3125(F N start L:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)):
    A.add start L=N∨
      ∃L',ClauseGrammarI M L' (RawWindowCode M (GlobalRawCode M F N) (A.add start L) L')∧
        leP A (A.add (A.add start L) L') N:=by
  obtain ⟨ep,he,ho,hclose,hcover⟩:=hc.2
  have he':A.succ ep=L:=by rw [←scEq3005 A P];exact he
  have ht:leP A (A.add start L) N:=by
    rw [←he',(C).addS]
    exact (succ_le_lt A C _ _).mpr ((strictPA3085 A P _ _).mp hclose.2.1)
  rcases (le_lt_or_eq A C _ _).mp ht with ht|heq
  · obtain ⟨start',L',_,hlo,hhi,hEnd,hc'⟩:=hg.2 _ ((strictPA3085 A P _ _).mpr ht)
    have hhi':ltP A (A.add start L) (A.add start' L'):=(strictPA3085 A P _ _).mp hhi
    rcases (le_lt_or_eq A C _ _).mp hlo with hlt|heq
    · rcases trichotomy A C start start' with hs|hs|hs
      · have hb:=clauseDisjoint3093 A P _ _ _ _ _ hc hc' hs
        exact False.elim (lt_not_le A C _ _ hlt hb)
      · subst start'
        have heL:=clauseLengthUnique3109 A P _ _ _ _ hc hc'
        subst L'
        exact False.elim (ATG.PAResearch.L2525.lt_irrefl A C _ hhi')
      · have hb:=clauseDisjoint3093 A P _ _ _ _ _ hc' hc hs
        exact False.elim (lt_not_le A C _ _ hhi' (le_trans A C _ _ _ hb (add_ge_left A _ _)))
    · subst start'
      exact Or.inr ⟨L',hc',hEnd⟩
  · exact Or.inl heq

-- At the true clause closing coordinate, the existing exact prefix
-- predicate includes every actual literal, hence is exactly RawHitI.
include P in
theorem closeHit3125(Q:A.α→A.α→Prop)(L ep x:A.α)
    (hc:ClauseGrammarI M L Q)(hep:A.succ ep=L)(hclose:Q ep one):
    ClausePrefixHit3093 A P Q x ep↔RawHitI M Q (fun i=>(M).bit i x):=by
  constructor
  · rintro ⟨i,a,p,hi,hl,hv⟩
    exact ⟨i,a,p,hl,hv⟩
  · rintro ⟨i,a,p,hl,hv⟩
    have ht:ltP A (literalEnd3093 A i a) ep:=(literalInside3125 A P Q L ep i a p hc hep hclose hl).2
    exact ⟨i,a,p,le_lt_trans A C _ _ _ (add_ge_left A _ _) ht,hl,hv⟩

-- Opening resets the satisfaction bit: no prior literal can start
-- strictly before the first post-opening position.
include P in
theorem firstPrefixFalse3125(Q:A.α→A.α→Prop)(L ep x:A.α)
    (hc:ClauseGrammarI M L Q)(hep:A.succ ep=L)(hclose:Q ep one):
    ¬ClausePrefixHit3093 A P Q x one:=by
  rintro ⟨i,a,p,hi,hl,hv⟩
  exact lt_not_le A C _ _ (literalInside3125 A P Q L ep i a p hc hep hclose hl).1
    ((lt_succ_le A C _ _).mp hi)

#print axioms firstClause3125
#print axioms nextClause3125
#print axioms closeHit3125
#print axioms firstPrefixFalse3125
end ATG.PAResearch.L2781
