import GlobalAdj3125
import DelimiterFrames3117
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "one" => oneA A
local notation "three" => num M 3
local notation "τ" => parserTime3093 A P

-- An actual clause boundary row is shared by the preceding token
-- endpoint and the next literal sign or closing delimiter.
include P in
theorem boundaryOwner3125(F N x u v start L j:A.α)(sat:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x j)
    (hb:RawWindowCode M (GlobalRawCode M F N) start L j one∨
      ∃a pol,RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) j a pol):
    fullOwnerRel3117 A P A.zero (num M (base (clauseMode3077 sat))) (A.succ (A.mul three (A.add start j)))
      (τ u v (A.add start j)) F N x u v:=by
  rcases hb with hclose|⟨a,pol,hl⟩
  · exact Or.inr (Or.inl ⟨start,L,j,_,hc,rfl,Or.inr ⟨sat,hclose,hs,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩⟩)
  · classical
    let pos:Bool:=decide (pol=one)
    let val:Bool:=decide ((M).bit a x)
    have hpos:pol=(if pos then one else A.zero):=by
      rcases hl.1 with h|h
      · have hn:pol≠one:=by rw [h.1];exact Ne.symm ((C).noZero _)
        have heq:pos=false:=by simp [pos,hn]
        rw [heq];exact h.1
      · have he:pol=one:=h.1
        have heq:pos=true:=by simp [pos,he]
        rw [heq];exact he
    have hval:val=true↔(M).bit a x:=by simp [val]
    exact Or.inl ⟨start,L,j,a,pol,_,hc,hl,rfl,sat,pos,val,hs,hpos,hval,Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩

include P in
theorem openingOwner3125(F N x u v start L:A.α)(first:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hf:first=true↔start=A.zero):
    fullOwnerRel3117 A P A.zero (num M (base (if first then 0 else 1))) (A.succ (A.mul three start)) (τ u v start) F N x u v:=by
  obtain ⟨ep,he,ho,hclose,hcov⟩:=hc.2
  have hh:A.add start A.zero=start:=(C).add0 _
  rw [←hh]
  exact Or.inr (Or.inl ⟨start,L,A.zero,_,hc,rfl,Or.inl ⟨first,ho,by rw [hh];exact hf,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩⟩)

include P in
theorem afterOpenOwner3125(F N x u v start L:A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)):
    fullOwnerRel3117 A P A.zero (num M (base 2)) (A.succ (A.mul three (A.succ start))) (τ u v (A.succ start)) F N x u v:=by
  obtain ⟨ep,he,ho,hclose,_⟩:=hc.2
  have he':A.succ ep=L:=by rw [←scEq3005 A P];exact he
  have hn:=afterOpen3125 A P _ L ep hc he' ho hclose
  have hs:false=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x one:=by
    simp [firstPrefixFalse3125 A P _ L ep x hc he' hclose]
  have h:=boundaryOwner3125 A P F N x u v start L one false hc hs
    (hn.imp And.right id)
  rw [add_one A C] at h
  exact h

include P in
theorem afterLiteralOwner3125(F N x u v start L i a pol:A.α)(sat pos val:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)
    (hp:pol=(if pos then one else A.zero))(hv:val=true↔(M).bit a x):
    fullOwnerRel3117 A P A.zero (num M (base (clauseMode3077 (sat || (val==pos)))))
      (A.succ (A.mul three (literalNext3109 A start i a))) (τ u v (literalNext3109 A start i a)) F N x u v:=by
  obtain ⟨ep,he,ho,hclose,_⟩:=hc.2
  have he':A.succ ep=L:=by rw [←scEq3005 A P];exact he
  have hn:=afterLiteral3125 A P _ L ep i a pol hc he' hclose hl
  have hh:=clausePrefixUpdate3093 A P _ x i a pol hc.1.2.2 hl
  have htest:((val==pos)=true)↔((M).bit a x↔pol=one):=by
    have hnz:A.zero≠one:=Ne.symm ((C).noZero A.zero)
    cases val <;> cases pos <;> simp [hp,←hv,hnz]
  have hsat:(sat || (val==pos))=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x (A.succ (literalEnd3093 A i a)):=by
    rw [hh,Bool.or_eq_true,hs,htest]
    rfl
  have h:=boundaryOwner3125 A P F N x u v start L (A.succ (literalEnd3093 A i a)) _ hc hsat
    (hn.imp And.right id)
  rw [(C).addS] at h
  exact h

include P in
theorem afterCloseOwner3125(F N x u v start L:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)):
    fullOwnerRel3117 A P A.zero (num M (base 1)) (A.succ (A.mul three (A.add start L)))
      (τ u v (A.add start L)) F N x u v:=by
  have hL:ltP A A.zero L:=by
    obtain ⟨ep,he,_,_,_⟩:=hc.2
    rw [←he,show suc M ep=A.succ ep from scEq3005 A P ep]
    exact succ_pos A C _
  have hpos:ltP A A.zero (A.add start L):=lt_le_trans A C _ _ _ hL (add_ge_right A C _ _)
  have hn: A.add start L≠A.zero:=pos_ne_zero A C _ hpos
  rcases nextClause3125 A P F N start L hg hc with he|⟨L',hc',_⟩
  · rw [he]
    exact Or.inr (Or.inr ⟨_,rfl,false,false,by simp [←he,hn],rfl,rfl,rfl,rfl⟩)
  · exact openingOwner3125 A P F N x u v _ L' false hc' (by simp [hn])

#print axioms boundaryOwner3125
#print axioms openingOwner3125
#print axioms afterOpenOwner3125
#print axioms afterLiteralOwner3125
#print axioms afterCloseOwner3125
end ATG.PAResearch.L2781
