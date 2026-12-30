import TimeBracket3133
import EndpointOwner3125
import LiteralCover3109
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
local notation "three" => num M 3
local notation "τ" => parserTime3093 A P

-- Actual raw token bracket within a valid global grammar is owned by
-- a delimiter or complete literal; all internal physical rows covered.
include P in
theorem bracketOwner3133(F N x u v t row:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (ht:ltP A t N)
    (hlo:leP A (τ u v t) row)(hhi:ltP A row (τ u v (A.succ t))):
    ∃p s h,fullOwnerRel3117 A P p s h row F N x u v:=by
  classical
  obtain ⟨start,L,_,hst,hend,hN,hc⟩:=hg.2 t ((strictPA3085 A P _ _).mpr ht)
  obtain ⟨d,hd⟩:=hst
  have hdL:strict M d L:=(strictPA3085 A P _ _).mpr
    (add_lt_cancel_left A C _ _ start (hd.symm ▸ (strictPA3085 A P _ _).mp hend))
  obtain ⟨code,hcode⟩:=hg.1.2.1 t (zero_le A C _) (by
    change strict M t (A.add A.zero N);rw [zero_add A C];exact (strictPA3085 A P _ _).mpr ht)
  have hraw:GlobalRawCode M F N (A.add start d) code:=hd.symm ▸ hcode
  have hw:RawWindowCode M (GlobalRawCode M F N) start L d code:=⟨hdL,hraw⟩
  obtain ⟨ep,hep,ho,hclose,hcov⟩:=hc.2
  rcases hcov d code hw with h|h|⟨i,a,pol,hl,_,hdi,hde,_⟩
  · obtain ⟨he,hcode⟩:=h;subst d;subst code
    let first:Bool:=decide (t=A.zero)
    have hf:first=true↔t=A.zero:=by simp [first]
    have ht0:GlobalRawCode M F N t (nv M 0):=by rw [←hd];exact ho.2
    have hh:ltP A row (A.add (τ u v t) three):=by
      have he:τ u v (A.succ t)=A.add (τ u v t) three:=(simpleTokenChrono3093 A P F N u v t 0 (Or.inl rfl) ht0 hcount).trans (addThree3109 A P _).symm
      rw [←he];exact hhi
    obtain ⟨p,s,h,hph⟩:=phaseCover3109 A P row (τ u v t) (A.succ (A.mul three t))
      (num M (base (if first then 0 else 1))) A.zero (num M 1) three hlo hh
    rw [←hd] at hf hph
    exact ⟨p,s,h,Or.inr (Or.inl ⟨start,L,A.zero,_,hc,rfl,Or.inl ⟨first,ho,hf,hph⟩⟩)⟩
  · obtain ⟨he,hcode⟩:=h;subst d;subst code
    let sat:Bool:=decide (ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x ep)
    have hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x ep:=by simp [sat]
    have ht1:GlobalRawCode M F N t (nv M 1):=by
      rw [←hd,numNV3085 A P,show num M 1=oneA A from zero_add A C _];exact hclose.2
    have hh:ltP A row (A.add (τ u v t) three):=by
      have he:τ u v (A.succ t)=A.add (τ u v t) three:=(simpleTokenChrono3093 A P F N u v t 1 (Or.inr rfl) ht1 hcount).trans (addThree3109 A P _).symm
      rw [←he];exact hhi
    obtain ⟨p,s,h,hph⟩:=phaseCover3109 A P row (τ u v t) (A.succ (A.mul three t))
      (num M (base (clauseMode3077 sat))) A.zero (num M 1) three hlo hh
    rw [←hd] at hph
    exact ⟨p,s,h,Or.inr (Or.inl ⟨start,L,ep,_,hc,rfl,Or.inr ⟨sat,hclose,hs,hph⟩⟩)⟩
  · have he:leP A d (literalEnd3093 A i a):=by
      change leP A d (A.add i (A.add a (nv M 2))) at hde
      have htwo:A.add a (nv M 2)=A.succ (A.succ a):=by
        rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
      rw [htwo] at hde
      exact hde
    have hlt:leP A (A.add start i) t:=hd ▸ add_mono_left A C _ _ start hdi
    have hrt:leP A (A.succ t) (literalNext3109 A start i a):=by
      obtain ⟨k,hk⟩:=add_mono_left A C _ _ start he
      unfold literalNext3109
      rw [hd] at hk
      exact ⟨k,by rw [succ_add A C,hk]⟩
    obtain ⟨hn,hf⟩:=literalTimeSpan3109 A P F N start L i a pol u v hcount hl
    have hleft:leP A (τ u v (A.add start i)) row:=le_trans A C _ _ _ (parserTimeMono3109 A P F N u v _ _ hcount hlt (lt_le A _ _ ht)) hlo
    have hright:ltP A row (litFinish3109 A P (τ u v (A.add start i)) a):=by
      rw [hf]
      exact lt_le_trans A C _ _ _ hhi (parserTimeMono3109 A P F N u v _ _ hcount hrt hn)
    let sat:Bool:=decide (ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)
    let pos:Bool:=decide (pol=oneA A)
    let val:Bool:=decide ((M).bit a x)
    have hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i:=by simp [sat]
    have hp:pol=(if pos then oneA A else A.zero):=by
      rcases hl.1 with h|h
      · have hn:pol≠oneA A:=by rw [h.1];exact Ne.symm ((C).noZero _)
        have heq:pos=false:=by simp [pos,hn]
        rw [heq];exact h.1
      · have he:pol=oneA A:=h.1
        have heq:pos=true:=by simp [pos,he]
        rw [heq];exact he
    have hv:val=true↔(M).bit a x:=by simp [val]
    obtain ⟨p,s,h,hph⟩:=literalPhaseCover3109 A P row (τ u v (A.add start i)) (A.mul three (A.add start i)) a
      (num M (base (clauseMode3077 sat))) (num M (base (literalMode3077 sat pos))) (num M (rewindMode3077 (sat || (val==pos)))) hleft hright
    exact ⟨p,s,h,Or.inl ⟨start,L,i,a,pol,_,hc,hl,rfl,sat,pos,val,hs,hp,hv,hph⟩⟩

include P in
theorem fullCoverage3133(F N x u v row:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hr:leP A row (A.succ (τ u v N))):
    ∃p s h,fullOwnerRel3117 A P p s h row F N x u v:=by
  classical
  rcases (le_lt_or_eq A C _ _).mp hr with hr|he
  · rcases (lt_succ_cases A C _ _).mp hr with hlt|he
    · obtain ⟨t,ht,hlo,hhi⟩:=timeBracket3133 A P F N u v row hc hlt
      exact bracketOwner3133 A P F N x u v t row hg hc ht hlo hhi
    · let first:Bool:=decide (N=A.zero)
      exact ⟨A.zero,num M (base (if first then 0 else 1)),A.succ (A.mul three N),Or.inr (Or.inr ⟨_,rfl,first,false,by simp [first],he,rfl,rfl,rfl⟩)⟩
  · let first:Bool:=decide (N=A.zero)
    exact ⟨A.zero,num M 66,A.succ (A.mul three N),Or.inr (Or.inr ⟨_,rfl,first,true,by simp [first],he,rfl,rfl,rfl⟩)⟩

#print axioms bracketOwner3133
#print axioms fullCoverage3133
end ATG.PAResearch.L2781
