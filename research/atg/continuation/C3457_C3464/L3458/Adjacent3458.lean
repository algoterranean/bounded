import ClauseTruth3093
import Cost3458
namespace ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- A genuine clause boundary j has no earlier literal whose occupied
-- interval reaches j. Then grammar coverage forces either close or
-- a unique new literal beginning exactly at j.
include P in
theorem boundaryOwner3458(Q:A.α→A.α→Prop)(L endp j:A.α)
    (hBlock:BlockOK M A.zero L Q)
    (hEnd:sc M endp=L)
    (hCov:∀u c,Q u c→
      (u=A.zero∧c=A.zero)∨(u=endp∧c=(M).one)∨
      ∃i a p,RawLiteralI M Q i a p∧strict M A.zero i∧
        leP A i u∧leP A u (A.add i (A.add a (nv M 2)))∧strict M (A.add i (A.add a (nv M 2))) endp)
    (hj0:ltP A A.zero j)(hj:leP A j endp)
    (hEarlier:∀i a p,RawLiteralI M Q i a p→ltP A i j→ltP A (literalEnd3093 A i a) j):
    j=endp∨∃a p,RawLiteralI M Q j a p:=by
  have hJL:ltP A j L:=by rw [←hEnd,scEq3005 A P];exact (lt_succ_le A C _ _).mpr hj
  obtain ⟨code,hcode⟩:=hBlock.2.1 j (zero_le A C _) (by change strict M j (A.add A.zero L);rw [zero_add A C];exact (strictPA3085 A P _ _).mpr hJL)
  rcases hCov j code hcode with hh|hh|⟨i,a,p,hlit,_,hlo,hhi,_⟩
  · exact False.elim (((strictPA3085 A P _ _).mpr hj0).2 hh.1.symm)
  · exact Or.inl hh.1
  · rcases (le_lt_or_eq A C _ _).mp hlo with hlt|he
    · have hBound:leP A j (literalEnd3093 A i a):=by
        unfold literalEnd3093
        rw [numNV3085 A P,numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl] at hhi
        simpa only [(C).addS,(C).add0] using hhi
      exact False.elim (lt_not_le A C _ _ (hEarlier i a p hlit hlt) hBound)
    · subst i;exact Or.inr ⟨a,p,hlit⟩

-- First post-open coordinate is either close (empty clause) or
-- first legal literal. No input roster is assumed.
include P in
theorem firstOwner3458(Q:A.α→A.α→Prop)(L endp:A.α)
    (hGrammar:ClauseGrammarI M L Q)(hEnd:sc M endp=L):
    (M).one=endp∨∃a p,RawLiteralI M Q (M).one a p:=by
  obtain ⟨e,he,hOpen,hClose,hCov⟩:=hGrammar.2
  have heq:e=endp:=by
    have hh:sc M e=sc M endp:=he.trans hEnd.symm
    rw [scEq3005 A P e,scEq3005 A P endp] at hh
    exact (C).inj _ _ hh
  subst e
  have hEndPos:ltP A A.zero endp:=by
    by_cases hz:endp=A.zero
    · subst endp
      have he: A.zero=(M).one:=hGrammar.1.2.2 _ _ _ hOpen hClose
      rw [show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)] at he
      exact False.elim ((C).noZero _ he.symm)
    · exact (strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hz⟩
  have hOne:leP A (M).one endp:=by
    rw [show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)]
    exact (succ_le_lt A C _ _).mpr hEndPos
  have hPos:ltP A A.zero (M).one:=by
    rw [show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)]
    exact succ_pos A C _
  apply boundaryOwner3458 A P Q L endp (M).one hGrammar.1 hEnd hCov hPos hOne
  intro i a p hi hlt
  have hi0:ltP A A.zero i:=by
    apply (strictPA3085 A P _ _).mp
    refine ⟨zero_le A C _,?_⟩
    intro he;subst i
    rcases hi.1 with hs|hs
    · have hh:=hGrammar.1.2.2 _ _ _ hOpen hs.2
      rw [numNV3085 A P] at hh
      have :0=3:=numInj2981 A P hh
      omega
    · have hh:=hGrammar.1.2.2 _ _ _ hOpen hs.2
      rw [numNV3085 A P] at hh
      have :0=2:=numInj2981 A P hh
      omega
  have hile:leP A (M).one i:=by
    rw [show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)]
    exact (succ_le_lt A C _ _).mpr hi0
  exact False.elim (lt_not_le A C _ _ hlt hile)


-- After a literal's end marker, the next coordinate is close or
-- begins a new literal; disjointness + unique names excludes overlaps.
include P in
theorem nextOwner3458(Q:A.α→A.α→Prop)(L endp i v pol:A.α)
    (hGrammar:ClauseGrammarI M L Q)(hEnd:sc M endp=L)(hLit:RawLiteralI M Q i v pol)
    (hLitEnd:ltP A (literalEnd3093 A i v) endp):
    A.succ (literalEnd3093 A i v)=endp∨∃a p,RawLiteralI M Q (A.succ (literalEnd3093 A i v)) a p:=by
  obtain ⟨e,he,hOpen,hClose,hCov⟩:=hGrammar.2
  have heq:e=endp:=by
    have hh:sc M e=sc M endp:=he.trans hEnd.symm
    rw [scEq3005 A P e,scEq3005 A P endp] at hh;exact (C).inj _ _ hh
  subst e
  let j:=A.succ (literalEnd3093 A i v)
  have hij:ltP A i j:=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  apply boundaryOwner3458 A P Q L endp j hGrammar.1 hEnd hCov (succ_pos A C _) ((succ_le_lt A C _ _).mpr hLitEnd)
  intro l a p hl hlj
  rcases trichotomy A C l i with hlt|heq|hgt
  · exact lt_trans A C _ _ _ (literalDisjoint3093 A P Q l a p i v pol hGrammar.1.2.2 hl hLit hlt) hij
  · subst l
    obtain ⟨ha,_⟩:=literalNameUnique3093 A P Q i a p v pol hGrammar.1.2.2 hl hLit
    subst a;exact lt_self_succ A C _
  · have hbad:=literalDisjoint3093 A P Q i v pol l a p hGrammar.1.2.2 hLit hl hgt
    exact False.elim (lt_not_le A C _ _ hbad ((lt_succ_le A C _ _).mp hlj))
#print axioms boundaryOwner3458
#print axioms firstOwner3458
#print axioms nextOwner3458
end ATG.PAResearch.L3458
