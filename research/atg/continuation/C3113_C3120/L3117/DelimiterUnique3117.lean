import DelimiterTime3117
import OwnerUnique3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "τ" => parserTime3093 A P

include P in
theorem clauseOwnerIndex3117(F N start L i start' L' i':A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hc':ClauseGrammarI M L' (RawWindowCode M (GlobalRawCode M F N) start' L'))
    (hi:strict M i L)(hi':strict M i' L')
    (ht:A.add start i=A.add start' i'):
    start=start'∧L=L'∧i=i':=by
  have hst:start=start':=by
    rcases trichotomy A C start start' with hlt|he|hlt
    · have hb:=clauseDisjoint3093 A P _ _ _ _ _ hc hc' hlt
      have hspan:=add_lt_mono_left A C _ _ start ((strictPA3085 A P _ _).mp hi)
      exact False.elim (lt_not_le A C _ _ hspan (le_trans A C _ _ _ hb (ht.symm ▸ add_ge_left A _ _)))
    · exact he
    · have hb:=clauseDisjoint3093 A P _ _ _ _ _ hc' hc hlt
      have hspan:=add_lt_mono_left A C _ _ start' ((strictPA3085 A P _ _).mp hi')
      exact False.elim (lt_not_le A C _ _ hspan (le_trans A C _ _ _ hb (ht ▸ add_ge_left A _ _)))
  subst start'
  exact ⟨rfl,clauseLengthUnique3109 A P _ _ _ _ hc hc',add_cancel_left A C _ _ _ ht⟩

include P in
theorem delimOwnerUnique3117(F N x u v row p s h p' s' h':A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:delimOwnerRel3117 A P p s h row F N x u v)
    (g':delimOwnerRel3117 A P p' s' h' row F N x u v):
    p=p'∧s=s'∧h=h':=by
  obtain ⟨start,L,i,r0,hc,hr,hg⟩:=g
  obtain ⟨start',L',i',r0',hc',hr',hg'⟩:=g'
  obtain ⟨hn,hlo,hhi⟩:=delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hg hr
  obtain ⟨hn',hlo',hhi'⟩:=delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hg' hr'
  obtain ⟨c,_,ht,hi,_,_⟩:=delimToken3117 A P _ _ _ _ _ _ _ _ _ _ _ hg
  obtain ⟨c',_,ht',hi',_,_⟩:=delimToken3117 A P _ _ _ _ _ _ _ _ _ _ _ hg'
  have htEq:A.add start i=A.add start' i':=by
    rcases trichotomy A C (A.add start i) (A.add start' i') with hlt|he|hlt
    · have hm:=parserTimeMono3109 A P F N u v _ _ hcount ((succ_le_lt A C _ _).mpr hlt) ((lt_le A _ _ ((strictPA3085 A P _ _).mp ht'.1)))
      exact False.elim (lt_not_le A C _ _ hhi (le_trans A C _ _ _ hm hlo'))
    · exact he
    · have hm:=parserTimeMono3109 A P F N u v _ _ hcount ((succ_le_lt A C _ _).mpr hlt) ((lt_le A _ _ ((strictPA3085 A P _ _).mp ht.1)))
      exact False.elim (lt_not_le A C _ _ hhi' (le_trans A C _ _ _ hm hlo))
  obtain ⟨rfl,rfl,rfl⟩:=clauseOwnerIndex3117 A P F N start L i start' L' i' hc hc' hi hi' htEq
  have he:r0=r0':=hr.trans hr'.symm
  subst r0'
  rcases hg with ⟨first,hc,hb,hp⟩|⟨sat,hc,hb,hp⟩ <;>
    rcases hg' with ⟨first',hc',hb',hp'⟩|⟨sat',hc',hb',hp'⟩
  · have he:first=first':=by cases first <;> cases first' <;> simp at hb hb' ⊢ <;> contradiction
    subst first'
    rw [hr] at hp
    exact phaseUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp'
  · have he:=rawTokenUnique3101 A P F N (A.add start i) _ _ hc.2 hc'.2
    exact False.elim ((C).noZero _ he.symm)
  · have he:=rawTokenUnique3101 A P F N (A.add start i) _ _ hc.2 hc'.2
    exact False.elim ((C).noZero _ he)
  · have he:sat=sat':=by cases sat <;> cases sat' <;> simp at hb hb' ⊢ <;> contradiction
    subst sat'
    rw [hr] at hp
    exact phaseUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp'

include P in
theorem literalDelimiterDisjoint3117(F N x u v row p s h p' s' h':A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:literalOwnerRel3109 A P p s h row F N x u v)
    (g':delimOwnerRel3117 A P p' s' h' row F N x u v):False:=by
  obtain ⟨start,L,i,a,pol,r0,hc,hl,hr,sat,pos,val,hs,hp,hv,hg⟩:=g
  obtain ⟨start',L',i',r0',hc',hr',hg'⟩:=g'
  obtain ⟨hn,hf⟩:=literalTimeSpan3109 A P F N start L i a pol u v hcount hl
  obtain ⟨hlo,hhi⟩:=literalPhaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg
  rw [hr,hf] at hhi
  rw [hr] at hlo
  obtain ⟨hn',hlo',hhi'⟩:=delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hg' hr'
  obtain ⟨c,hc',ht',_,_,_⟩:=delimToken3117 A P _ _ _ _ _ _ _ _ _ _ _ hg'
  by_cases ht:ltP A (A.add start' i') (A.add start i)
  · have hstartN:leP A (A.add start i) N:=by
      rcases hl.1 with h|h
      · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
      · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
    have hm:=parserTimeMono3109 A P F N u v _ _ hcount ((succ_le_lt A C _ _).mpr ht) hstartN
    exact lt_not_le A C _ _ hhi' (le_trans A C _ _ _ hm hlo)
  · have ht:=not_lt_le A C _ _ ht
    have he:=delimOutsideLiteral3117 A P F N start L i a pol (A.add start' i') c hc' ht' hl ht
    have hm:=parserTimeMono3109 A P F N u v _ _ hcount he (lt_le A _ _ ((strictPA3085 A P _ _).mp ht'.1))
    exact lt_not_le A C _ _ hhi (le_trans A C _ _ _ hm hlo')

#print axioms clauseOwnerIndex3117
#print axioms delimOwnerUnique3117
#print axioms literalDelimiterDisjoint3117
end ATG.PAResearch.L2781
