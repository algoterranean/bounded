import FullOwner3117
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

include P in
theorem literalInside3125(Q:A.α→A.α→Prop)(L ep i a pol:A.α)
    (hc:ClauseGrammarI M L Q)(hep:A.succ ep=L)(hclose:Q ep one)
    (hl:RawLiteralI M Q i a pol):
    ltP A A.zero i∧ltP A (literalEnd3093 A i a) ep:=by
  obtain ⟨e,he,ho,hc',_⟩:=hc.2
  have he':A.succ e=L:=by rw [←scEq3005 A P];exact he
  have hep':e=ep:=(C).inj _ _ (he'.trans hep.symm)
  subst e
  have hi:i≠A.zero:=by
    intro hz
    subst i
    rcases hl.1 with hh|hh
    · have he:=hc.1.2.2 _ _ _ ho hh.2
      change num M 0=nv M 3 at he
      rw [numNV3085 A P] at he
      have :0=3:=numInj2981 A P he
      omega
    · have he:=hc.1.2.2 _ _ _ ho hh.2
      change num M 0=nv M 2 at he
      rw [numNV3085 A P] at he
      have :0=2:=numInj2981 A P he
      omega
  have hend:=rawLiteralEnd3093 A P Q i a pol hl
  have hb:= (hc.1.1 _ _ hend).2
  change strict M (literalEnd3093 A i a) (A.add A.zero L) at hb
  rw [zero_add A C,←hep] at hb
  have hle:leP A (literalEnd3093 A i a) ep:=(lt_succ_le A C _ _).mp ((strictPA3085 A P _ _).mp hb)
  have hne:literalEnd3093 A i a≠ep:=by
    intro he
    rw [he] at hend
    have hh:=hc.1.2.2 _ _ _ hend hclose
    rw [numNV3085 A P,←show num M 1=oneA A from zero_add A C _] at hh
    have :5=1:=numInj2981 A P hh
    omega
  exact ⟨(zero_or_pos A C i).resolve_left hi,((le_lt_or_eq A C _ _).mp hle).resolve_right hne⟩

-- Next token after clause opener or a complete literal lies on a
-- genuine grammar boundary, never in the interior of another literal.
include P in
theorem clauseBoundary3125(Q:A.α→A.α→Prop)(L ep j:A.α)
    (hc:ClauseGrammarI M L Q)(hep:A.succ ep=L)(hclose:Q ep one)
    (hj:ltP A A.zero j)(hje:leP A j ep)
    (hno:∀i a pol,RawLiteralI M Q i a pol→ltP A i j→ltP A (literalEnd3093 A i a) j):
    (j=ep∧Q j one)∨∃a pol,RawLiteralI M Q j a pol:=by
  by_cases he:j=ep
  · exact Or.inl ⟨he,he.symm ▸ hclose⟩
  · have hlt:ltP A j ep:=((le_lt_or_eq A C _ _).mp hje).resolve_right he
    have hjL:ltP A j L:=hep ▸ lt_trans A C _ _ _ hlt (lt_self_succ A C _)
    obtain ⟨c,hc'⟩:=hc.1.2.1 j (zero_le A C _) (by
      change strict M j (A.add A.zero L);rw [zero_add A C];exact (strictPA3085 A P _ _).mpr hjL)
    obtain ⟨e,he',_,_,hcover⟩:=hc.2
    have he'':A.succ e=L:=by rw [←scEq3005 A P];exact he'
    have heq:e=ep:=(C).inj _ _ (he''.trans hep.symm)
    subst e
    rcases hcover j c hc' with h|h|⟨i,a,p,hl,_,hlo,hhi,_⟩
    · exact False.elim (pos_ne_zero A C _ hj h.1)
    · exact False.elim (he h.1)
    · rcases (le_lt_or_eq A C _ _).mp hlo with hlt'|heq
      · have hhi':leP A j (literalEnd3093 A i a):=by
          change leP A j (A.add i (A.add a (nv M 2))) at hhi
          have hu:A.add a (nv M 2)=A.succ (A.succ a):=by
            rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
          rw [hu] at hhi;exact hhi
        exact False.elim (lt_not_le A C _ _ (hno i a p hl hlt') hhi')
      · exact Or.inr ⟨a,p,heq ▸ hl⟩

include P in
theorem afterOpen3125(Q:A.α→A.α→Prop)(L ep:A.α)
    (hc:ClauseGrammarI M L Q)(hep:A.succ ep=L)(ho:Q A.zero A.zero)(hclose:Q ep one):
    (one=ep∧Q one one)∨∃a pol,RawLiteralI M Q one a pol:=by
  have hne:ep≠A.zero:=by
    intro he
    have hh:=hc.1.2.2 _ _ _ ho (he ▸ hclose)
    exact (C).noZero _ hh.symm
  have hpos:ltP A A.zero ep:=(zero_or_pos A C ep).resolve_left hne
  refine clauseBoundary3125 A P Q L ep one hc hep hclose (succ_pos A C _) (one_le_of_pos A C ep hpos) ?_
  intro i a pol hl hi
  have he:leP A i A.zero:=(lt_succ_le A C _ _).mp hi
  have hpos':= (literalInside3125 A P Q L ep i a pol hc hep hclose hl).1
  exact False.elim (lt_not_le A C _ _ hpos' he)

include P in
theorem afterLiteral3125(Q:A.α→A.α→Prop)(L ep i a pol:A.α)
    (hc:ClauseGrammarI M L Q)(hep:A.succ ep=L)(hclose:Q ep one)
    (hl:RawLiteralI M Q i a pol):
    let j:=A.succ (literalEnd3093 A i a)
    (j=ep∧Q j one)∨∃a' pol',RawLiteralI M Q j a' pol':=by
  dsimp
  have hinside:ltP A (literalEnd3093 A i a) ep:=(literalInside3125 A P Q L ep i a pol hc hep hclose hl).2
  refine clauseBoundary3125 A P Q L ep _ hc hep hclose (succ_pos A C _) ((succ_le_lt A C _ _).mpr hinside) ?_
  intro k b q hk hlt
  have hle:leP A k (literalEnd3093 A i a):=(lt_succ_le A C _ _).mp hlt
  rcases trichotomy A C k i with hki|he|hik
  · have hdis:=literalDisjoint3093 A P Q k b q i a pol hc.1.2.2 hk hl hki
    exact lt_le_trans A C _ _ _ hdis (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
  · subst k
    obtain ⟨rfl,rfl⟩:=literalNameUnique3093 A P Q i b q a pol hc.1.2.2 hk hl
    exact lt_self_succ A C _
  · exact False.elim (lt_not_le A C _ _ (literalDisjoint3093 A P Q i a pol k b q hc.1.2.2 hl hk hik) hle)

#print axioms literalInside3125
#print axioms clauseBoundary3125
#print axioms afterOpen3125
#print axioms afterLiteral3125
end ATG.PAResearch.L2781
