import OwnerTime3109
import LiteralUnique3109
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

include P in
theorem literalOwnerUnique3109(F N x u v row p s h p' s' h':A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:literalOwnerRel3109 A P p s h row F N x u v)
    (g':literalOwnerRel3109 A P p' s' h' row F N x u v):
    p=p'∧s=s'∧h=h':=by
  obtain ⟨start,L,i,a,pol,r0,hc,hl,hr,sat,pos,val,hs,hp,hv,hg⟩:=g
  obtain ⟨start',L',i',a',pol',r0',hc',hl',hr',sat',pos',val',hs',hp',hv',hg'⟩:=g'
  obtain ⟨hn,hf⟩:=literalTimeSpan3109 A P F N start L i a pol u v hcount hl
  obtain ⟨hn',hf'⟩:=literalTimeSpan3109 A P F N start' L' i' a' pol' u v hcount hl'
  obtain ⟨hlo,hhi⟩:=literalPhaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg
  obtain ⟨hlo',hhi'⟩:=literalPhaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg'
  rw [hr,hf] at hhi
  rw [hr',hf'] at hhi'
  rw [hr] at hlo
  rw [hr'] at hlo'
  have hstartN:leP A (A.add start i) N:=by
    rcases hl.1 with h|h
    · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
    · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
  have hstartN':leP A (A.add start' i') N:=by
    rcases hl'.1 with h|h
    · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
    · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
  have ht:A.add start i=A.add start' i':=by
    rcases trichotomy A C (A.add start i) (A.add start' i') with hlt|he|hlt
    · have he:=literalTokenOrder3109 A P F N start L i a pol start' L' i' a' pol' hc hc' hl hl' hlt
      have hm:=parserTimeMono3109 A P F N u v _ _ hcount he hstartN'
      exact False.elim (lt_not_le A C _ _ hhi (le_trans A C _ _ _ hm hlo'))
    · exact he
    · have he:=literalTokenOrder3109 A P F N start' L' i' a' pol' start L i a pol hc' hc hl' hl hlt
      have hm:=parserTimeMono3109 A P F N u v _ _ hcount he hstartN
      exact False.elim (lt_not_le A C _ _ hhi' (le_trans A C _ _ _ hm hlo))
  have hst:start=start':=by
    rcases trichotomy A C start start' with hl0|he|hl0
    · have hd:=clauseDisjoint3093 A P _ _ _ _ _ hc hc' hl0
      have hspan:ltP A (A.add start i) (A.add start L):=(literalTokenInClause3109 A P F N start L i a pol hl).2
      have hr':leP A (A.add start L) (A.add start i):=le_trans A C _ _ _ hd (ht.symm ▸ add_ge_left A _ _)
      exact False.elim (lt_not_le A C _ _ hspan hr')
    · exact he
    · have hd:=clauseDisjoint3093 A P _ _ _ _ _ hc' hc hl0
      have hspan:ltP A (A.add start' i') (A.add start' L'):=(literalTokenInClause3109 A P F N start' L' i' a' pol' hl').2
      have hr':leP A (A.add start' L') (A.add start' i'):=le_trans A C _ _ _ hd (ht ▸ add_ge_left A _ _)
      exact False.elim (lt_not_le A C _ _ hspan hr')
  subst start'
  have hL:=clauseLengthUnique3109 A P _ _ _ _ hc hc'
  subst L'
  have hi:i=i':=add_cancel_left A C _ _ _ ht
  subst i'
  obtain ⟨rfl,rfl⟩:=literalNameUnique3093 A P _ _ _ _ _ _ hc.1.2.2 hl hl'
  have hsat:sat=sat':=by cases sat <;> cases sat' <;> simp at hs hs' ⊢ <;> contradiction
  have hpos:pos=pos':=by
    cases pos <;> cases pos' <;> simp at hp hp' ⊢
    · have he:=hp.symm.trans hp'
      exact False.elim ((C).noZero _ he.symm)
    · have he:=hp.symm.trans hp'
      exact False.elim ((C).noZero _ he)
  have hval:val=val':=by cases val <;> cases val' <;> simp at hv hv' ⊢ <;> contradiction
  subst sat';subst pos';subst val'
  have he:r0=r0':=hr.trans hr'.symm
  subst r0'
  rw [hr] at hg
  exact literalPhaseUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hg hg'

#print axioms literalOwnerUnique3109
end ATG.PAResearch.L2781
