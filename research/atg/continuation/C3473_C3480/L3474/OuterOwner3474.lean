import FullHit3466
import ClauseD3101
import ClausePartition3093
namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

def ActualClause3474(F m t L:A.α):Prop:=
 ltP A A.zero L ∧ leP A (A.add t L) m ∧ ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)

include P in
theorem clauseLengthUnique3474(F m t L K:A.α)
 (hL:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L))
 (hK:ClauseGrammarI M K (RawWindowCode M (GlobalRawCode M F m) t K)):L=K:=by
 have noShort(x y:A.α)(hx:ClauseGrammarI M x (RawWindowCode M (GlobalRawCode M F m) t x))
   (hy:ClauseGrammarI M y (RawWindowCode M (GlobalRawCode M F m) t y))(hlt:ltP A x y):False:=by
   obtain ⟨a,ha,_,hac,_⟩:=hx.2
   obtain ⟨b,hb,_,_,_⟩:=hy.2
   have hax:ltP A a x:=by rw [←ha,show suc M a=A.succ a from scEq3005 A P a];exact lt_self_succ A C _
   have hac':RawWindowCode M (GlobalRawCode M F m) t y a (nv M 1):=by
     rw [numNV3085 A P,←oneNum3370 A P]
     exact ⟨(strictPA3085 A P _ _).mpr (lt_trans A C _ _ _ hax hlt),hac.2⟩
   have he:=closeUnique3466 A P F m t y a b hy hb hac'
   have hxy:x=y:=ha.symm.trans (he ▸ hb)
   exact lt_irrefl A C _ (hxy ▸ hlt)
 rcases trichotomy A C L K with h|h|h
 · exact False.elim (noShort L K hL hK h)
 · exact h
 · exact False.elim (noShort K L hK hL h)

include P in
theorem outerFirst3474(F m:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m):
 A.zero=m∨∃L,ActualClause3474 A P F m A.zero L:=by
 by_cases he:A.zero=m
 · exact Or.inl he
 · have hlt:ltP A A.zero m:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,he⟩
   obtain ⟨t,L,hL,ht,_,hm,hc⟩:=hGrammar.2 A.zero ((strictPA3085 A P _ _).mpr hlt)
   have hz:t=A.zero:=le_antisymm A C _ _ ht (zero_le A C _)
   subst t
   exact Or.inr ⟨L,(strictPA3085 A P _ _).mp hL,hm,hc⟩

include P in
theorem outerNext3474(F m t L:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (h:ActualClause3474 A P F m t L):
 A.add t L=m∨∃K,ActualClause3474 A P F m (A.add t L) K:=by
 let d:=A.add t L
 rcases (le_lt_or_eq A C _ _).mp h.2.1 with hd|hd
 · obtain ⟨s,K,hK,hs,hdK,hm,hg⟩:=hGrammar.2 d ((strictPA3085 A P _ _).mpr hd)
   change leP A s d at hs
   have hdK':ltP A d (A.add s K):=(strictPA3085 A P _ _).mp hdK
   have hst:s=d:=by
     rcases trichotomy A C s t with hlt|he|hgt
     · have hn:=clauseDisjoint3093 A P _ s K t L hg h.2.2 hlt
       exact False.elim (lt_not_le A C _ _ hdK' (le_trans A C _ _ _ hn (add_ge_left A _ _)))
     · subst s
       have he:=clauseLengthUnique3474 A P F m t L K h.2.2 hg
       exact False.elim (lt_irrefl A C _ (he.symm ▸ hdK'))
     · have hn:=clauseDisjoint3093 A P _ t L s K h.2.2 hg hgt
       exact le_antisymm A C _ _ hs hn
   subst s
   exact Or.inr ⟨K,(strictPA3085 A P _ _).mp hK,hm,hg⟩
 · exact Or.inl hd

#print axioms clauseLengthUnique3474
#print axioms outerFirst3474
#print axioms outerNext3474
end ATG.PAResearch.L3474
