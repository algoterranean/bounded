import DelimiterD3117
import OwnerTime3109
import PhaseUniq3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3
local notation "τ" => parserTime3093 A P

include P in
theorem delimToken3117(p s h row F N x start L i r0:A.α)
    (g:delimModesRel3117 A P p s h row F N x start L i r0):
    ∃c:Nat,(c=0∨c=1)∧GlobalRawCode M F N (A.add start i) (nv M c)∧strict M i L∧
       ∃m:Nat,delimPhaseRel3117 A P p s h row r0 (A.add start i) m:=by
  rcases g with ⟨first,hc,hf,hph⟩|⟨sat,hc,hs,hph⟩
  · exact ⟨0,Or.inl rfl,hc.2,hc.1,_,hph⟩
  · refine ⟨1,Or.inr rfl,?_,hc.1,_,hph⟩
    rw [numNV3085 A P,show num M 1=oneA A from zero_add A C _]
    exact hc.2

include P in
theorem delimSpan3117(p s h row F N x start L i r0 u v:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:delimModesRel3117 A P p s h row F N x start L i r0)
    (hr:r0=τ u v (A.add start i)):
    leP A (A.succ (A.add start i)) N∧
    leP A (τ u v (A.add start i)) row∧ltP A row (τ u v (A.succ (A.add start i))):=by
  obtain ⟨c,hc',ht,_,m,hph⟩:=delimToken3117 A P _ _ _ _ _ _ _ _ _ _ _ g
  have hbound:leP A (A.succ (A.add start i)) N:=(succ_le_lt A C _ _).mpr ((strictPA3085 A P _ _).mp ht.1)
  have hs:=simpleTokenChrono3093 A P F N u v (A.add start i) c hc' ht hc
  obtain ⟨hlo,hhi⟩:=phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hph
  rw [hr] at hlo hhi
  have hh:τ u v (A.succ (A.add start i))=A.add (τ u v (A.add start i)) three:=hs.trans (addThree3109 A P _).symm
  rw [hh]
  exact ⟨hbound,hlo,hhi⟩

-- Global interval disjointness uses actual raw token uniqueness, not an
-- external assumption that the requested delimiter is correctly placed.
include P in
theorem delimOutsideLiteral3117(F N start L i a pol t:A.α)(c:Nat)(hc:c=0∨c=1)
    (hd:GlobalRawCode M F N t (nv M c))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (ht:leP A (A.add start i) t):
    leP A (literalNext3109 A start i a) t:=by
  by_contra hnot
  have hlt:ltP A t (literalNext3109 A start i a):=by
    by_contra h;exact hnot (not_lt_le A C _ _ h)
  have hi:leP A t (A.add start (literalEnd3093 A i a)):=(lt_succ_le A C _ _).mp hlt
  obtain ⟨d,hd'⟩:=le_trans A C _ _ _ (add_ge_left A start i) ht
  have hlo:leP A i d:=add_le_cancel_left A C _ _ start (hd'.symm ▸ ht)
  have hhi:leP A d (literalEnd3093 A i a):=add_le_cancel_left A C _ _ start (hd'.symm ▸ hi)
  rcases literalOccupied3093 A P _ _ _ _ _ hl hlo hhi with h|h|h|h
  all_goals
    have ht':GlobalRawCode M F N (A.add start d) _:=h.2
    rw [hd'] at ht'
    have he:=rawTokenUnique3101 A P F N t _ _ hd ht'
    rw [numNV3085 A P,numNV3085 A P] at he
    have hh:=numInj2981 A P he
    omega

#print axioms delimToken3117
#print axioms delimSpan3117
#print axioms delimOutsideLiteral3117
end ATG.PAResearch.L2781
