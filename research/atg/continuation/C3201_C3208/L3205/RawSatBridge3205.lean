import NameMax3205
import LeastSat3165
import PaperIOrdinaryVerifier
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.OrdinaryVerifier ATGPaperIIIV0Arith
open Arithmetic (feval push)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "n3" => num M 3

include P in
theorem rawSatTransfer3205(F N x y:A.α)
    (hbit:∀j,HasName3205 A P F N j→((M).bit j x↔(M).bit j y))
    (hs:RawSat3165 A P F N x):RawSat3165 A P F N y:=by
  intro start L hc
  obtain ⟨pos,a,pol,hl,hh⟩:=hs start L hc
  exact ⟨pos,a,pol,hl,(hbit a ⟨start,L,pos,pol,hc,hl⟩).symm.trans hh⟩
include P in
theorem emptyGrammarSat3205(F x:A.α):RawSat3165 A P F A.zero x:=by
  intro start L hc
  obtain ⟨endp,hend,hopen,hclose,_⟩:=hc.2
  have hlt:ltP A (A.add start A.zero) A.zero:=(strictPA3085 A P _ _).mp hopen.2.1
  exact False.elim (not_lt_zero A C _ hlt)
include P in
theorem actualValFromRaw3205(F N x:A.α)
    (hlen:(M).length F=A.succ (A.mul n3 N))
    (hs:RawSat3165 A P F N x)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N):NumericSat A P F:=by
  classical
  by_cases hz:N=A.zero
  · have hlenF:(M).length F=oneA A:=by rw [hlen,hz,(C).mul0];rfl
    have hw:(M).length (oneA A)=oneA A:=by
      exact ((actualWordGraphs E (expanded_base A C) (expanded_beta A C) (expanded_induction A C)
        (expanded_half A C) (expanded_length_laws A C)).len_exact _ _ |>.mp
        (Or.inr ⟨A.zero,rfl,(div_at_zero A P _ _).mpr rfl⟩)).symm
    refine ⟨oneA A,(rawCheck_exact A P _ _).mpr ?_⟩
    change _∨((M).length F=oneA A∧(M).bit A.zero F∧(M).length (oneA A)=oneA A∧(M).bit A.zero (oneA A))
    exact Or.inr ⟨hlenF,actual_last_bit A P F A.zero hlenF,hw,actual_last_bit A P _ _ hw⟩
  · have hpos:ltP A A.zero N:=(zero_or_pos A C N).resolve_left hz
    obtain ⟨start,L,_,_,_,_,hc⟩:=hg.2 A.zero ((strictPA3085 A P _ _).mpr hpos)
    obtain ⟨pos,a,pol,hl,hh⟩:=hs start L hc
    obtain ⟨cap,hcap,hmax⟩:=maxName3205 A P F N ⟨a,start,L,pos,pol,hc,hl⟩
    obtain ⟨w,hw,hbits,hmark⟩:=actual_marked_comprehension A P (bitD (.var 1) (.var 0)) (A.succ cap) (fun _=>x)
    have hs':RawSat3165 A P F N w:=rawSatTransfer3205 A P F N x w
      (fun j hj=>by have hb:=hbits j ((lt_succ_le A C _ _).mpr (hmax j hj)); rw [bitD_internal E (expanded_base A C) (expanded_half A C)] at hb; exact hb.symm) hs
    have hV:GlobalRawVerifier M F w N:=by
      refine ⟨?_,?_,hg,cap,?_,?_,?_,hcap,hs'⟩
      · rw [actual_suc A P,numNV3085 A P];exact hlen
      · rw [numNV3085 A P];exact actual_last_bit A P F _ hlen
      · rw [actual_suc A P,actual_suc A P];exact hw
      · rw [actual_suc A P];exact hmark
      · intro start L hc i a pol hl
        exact hmax a ⟨start,L,i,pol,hc,hl⟩
    refine ⟨w,(rawCheck_exact A P _ _).mpr (Or.inl ?_)⟩
    exact (actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F w)) (literalPAV03205 A P) (rawInputs M F w) _).mpr ⟨N,hV⟩

include P in
theorem rawFromActualVal3205(F N:A.α)
    (hlen:(M).length F=A.succ (A.mul n3 N))
    (hSat:NumericSat A P F):
    ∃x,(M).length x=A.succ (A.mul n3 N)∧RawSat3165 A P F N x:=by
  obtain ⟨w,hw⟩:=hSat
  have hv:Eval M (fun _=>A.zero) (rawInputs M F w) ordinaryRawVerifierFormula:=(rawCheck_exact A P _ _).mp hw
  obtain ⟨x,hx,hbits,_⟩:=actual_marked_comprehension A P (bitD (.var 1) (.var 0)) (A.mul n3 N) (fun _=>w)
  refine ⟨x,hx,?_⟩
  rcases hv with h|hempty
  · obtain ⟨N',hV⟩:=(actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F w)) (literalPAV03205 A P) (rawInputs M F w) _).mp h
    have hN:N=N':=token_count_from_lengthI (basic_facts M (literalPAV03205 A P) (rawInputs M F w)) (literalPAV03205 A P) (rawInputs M F w) F N N'
      (by rw [actual_suc A P,numNV3085 A P];exact hlen) hV.1
    subst N'
    obtain ⟨_,_,_,cap,_,_,_,_,hSat⟩:=hV
    exact rawSatTransfer3205 A P F N w x
      (fun j ⟨start,L,i,pol,_,hl⟩=>by have hb:=hbits j (rawNameBound3133 A P F N start L i j pol hl); rw [bitD_internal E (expanded_base A C) (expanded_half A C)] at hb; exact hb.symm) hSat
  · have he:(M).length F=oneA A:=hempty.1
    have hN:A.mul n3 N=A.zero:=(C).inj _ _ (hlen.symm.trans he)
    have hn:N=A.zero:=by
      rcases zero_or_succ A C N with rfl|⟨k,rfl⟩
      · rfl
      · rw [(C).mulS] at hN
        have hpos:ltP A A.zero n3:=by rw [numSucc2973 A P 2];exact succ_pos A C _
        exact False.elim (not_lt_zero A C _ (hN ▸ lt_le_trans A C _ _ _ hpos (add_ge_right A C _ _)))
    subst N;exact emptyGrammarSat3205 A P F x
#print axioms rawSatTransfer3205
#print axioms emptyGrammarSat3205
#print axioms actualValFromRaw3205
#print axioms rawFromActualVal3205
end ATG.PAResearch.L3205
