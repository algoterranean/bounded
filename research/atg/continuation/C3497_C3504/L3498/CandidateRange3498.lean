import LastAssignment3165
import PowerAbsorb3321
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "B" => expanded_beta A C
local notation "I" => expanded_induction A C
local notation "Q" => expanded_half A C
local notation "L" => expanded_length_laws A C
local notation "M" => actual_PA_words A P
local notation "p2" => powRun A P (twoA A)

-- Candidate marked word as actual prior numeric word, marker at exact width.
def Candidate3498(x width:A.α):Prop:=(M).length x=A.succ width
def CandidateDomain3498(x n:A.α):Prop:=∃width,leP A width n∧Candidate3498 A P x width

include P in
theorem powTwoGraph3498(k:A.α):PowGraph A P (twoA A) k (p2 k):=
 (powRun_graph A P (twoA A) k _).mpr rfl
include P in
theorem powTwoPositive3498(k:A.α):ltP A A.zero (p2 k):=
 powTwoPos3165 A P k _ (powTwoGraph3498 A P k)
theorem powTwoMono3498(k l:A.α)(h:leP A k l):leP A (p2 k) (p2 l):=
 powerExpMono3321 A P (twoA A) _ _ (lt_le A _ _ (lt_self_succ A C (oneA A))) h

theorem candidateRange3498(x width:A.α):
 Candidate3498 A P x width↔leP A (p2 width) x∧ltP A x (p2 (A.succ width)):=
 markedAssignmentRange2941 A P x width _ _ (powTwoGraph3498 A P width) (powTwoGraph3498 A P (A.succ width))

include P in
theorem candidatePos3498(x width:A.α)(h:Candidate3498 A P x width):ltP A A.zero x:=
 lt_le_trans A C _ _ _ (powTwoPositive3498 A P width) ((candidateRange3498 A P x width).mp h).1

-- New aggregate variable-width domain: all positive numeric marked
-- words strictly below 2^(n+1), no padding aliases and no holes.
include P in
theorem candidateDomainRange3498(x n:A.α):
 CandidateDomain3498 A P x n↔ltP A A.zero x∧ltP A x (p2 (A.succ n)):=by
 constructor
 · rintro ⟨w,hw,hx⟩
   have hsucc:leP A (A.succ w) (A.succ n):=by
     obtain ⟨d,hd⟩:=hw;exact ⟨d,by rw [succ_add A C,hd]⟩
   exact ⟨candidatePos3498 A P x w hx,lt_le_trans A C _ _ _ ((candidateRange3498 A P x w).mp hx).2 (powTwoMono3498 A P _ _ hsucc)⟩
 · rintro ⟨hpos,hlt⟩
   have hne:x≠A.zero:=((strictPA3085 A P _ _).mpr hpos).2.symm
   obtain ⟨w,hw⟩:=highest_internal_exists E H B I Q L x hne
   have hlen:Candidate3498 A P x w:=(((actualWordGraphs E H B I Q L).len_exact _ _).mp (Or.inr ⟨w,rfl,hw⟩)).symm
   refine ⟨w,?_,hlen⟩
   by_contra hn
   have hwlt:ltP A n w:=by
     rcases trichotomy A C n w with h|h|h
     · exact h
     · exact False.elim (hn (h ▸ le_refl A C _))
     · exact False.elim (hn (lt_le A _ _ h))
   have hp:=powTwoMono3498 A P _ _ ((succ_le_lt A C _ _).mpr hwlt)
   exact lt_not_le A C _ _ hlt (le_trans A C _ _ _ hp ((candidateRange3498 A P x w).mp hlen).1)

include P in
theorem candidateWidthUnique3498(x w v:A.α)(hw:Candidate3498 A P x w)(hv:Candidate3498 A P x v):w=v:=
 (C).inj _ _ (hw.symm.trans hv)

include P in
theorem smallerWidthFirst3498(x y w v:A.α)(hx:Candidate3498 A P x w)(hy:Candidate3498 A P y v)(h:ltP A w v):
 ltP A x y:=
 lt_le_trans A C _ _ _ ((candidateRange3498 A P x w).mp hx).2
  (le_trans A C _ _ _ (powTwoMono3498 A P _ _ ((succ_le_lt A C _ _).mpr h)) ((candidateRange3498 A P y v).mp hy).1)
include P in
theorem numericWidthMono3498(x y w v:A.α)(hx:Candidate3498 A P x w)(hy:Candidate3498 A P y v)(h:leP A x y):
 leP A w v:=not_lt_le A C _ _ (fun hlt=>lt_not_le A C _ _ (smallerWidthFirst3498 A P y x v w hy hx hlt) h)

-- The fixed-width payload is uniquely the residual x-2^w, and its
-- bounds are exact. No external subtraction operation or representation.
include P in
theorem payloadExists3498(x w:A.α)(hx:Candidate3498 A P x w):
 ∃a,ltP A a (p2 w)∧x=A.add (p2 w) a∧∀b,x=A.add (p2 w) b→b=a:=by
 obtain ⟨hlo,hhi⟩:=(candidateRange3498 A P x w).mp hx
 obtain ⟨a,he⟩:=hlo
 refine ⟨a,?_,he.symm,?_⟩
 · rw [←he,power_succ,two_mul A C] at hhi
   exact add_lt_cancel_left A C _ _ _ hhi
 · intro b hb;exact add_cancel_left A C _ _ _ (hb.symm.trans he.symm)

#print axioms powTwoGraph3498
#print axioms powTwoPositive3498
#print axioms powTwoMono3498
#print axioms candidateRange3498
#print axioms candidatePos3498
#print axioms candidateDomainRange3498
#print axioms candidateWidthUnique3498
#print axioms smallerWidthFirst3498
#print axioms numericWidthMono3498
#print axioms payloadExists3498
end ATG.PAResearch.L3498
