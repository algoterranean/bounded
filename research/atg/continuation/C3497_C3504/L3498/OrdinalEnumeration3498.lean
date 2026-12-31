import CandidateRange3498
import LeastFormula3490
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321 ATG.PAResearch.L3490
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted
open Arithmetic (feval beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "B" => expanded_beta A C
local notation "M" => actual_PA_words A P
local notation "p2" => powRun A P (twoA A)

include P in
theorem succLt3498(x y:A.α):ltP A (A.succ x) (A.succ y)↔ltP A x y:=by
 unfold ltP
 constructor
 · rintro ⟨d,h⟩;rw [succ_add A C] at h;exact ⟨d,(C).inj _ _ h⟩
 · rintro ⟨d,h⟩;exact ⟨d,by rw [succ_add A C,h]⟩

-- Paid actual beta roster of all positive marked numeric words up to
-- width n. Count is internal 2^(n+1)-1, zero-based ordinal j stores j+1.
structure CandidateEnum3498(n last a b:A.α):Prop where
 cutoff:A.succ last=p2 (A.succ n)
 entries:∀j,ltP A j last→beta E a b j=A.succ j

include P in
theorem enumExists3498(n:A.α):∃last a b,CandidateEnum3498 A P n last a b:=by
 have hn:ltP A A.zero (p2 (A.succ n)):=powTwoPositive3498 A P _
 have hne:p2 (A.succ n)≠A.zero:=((strictPA3085 A P _ _).mpr hn).2.symm
 obtain ⟨last,hLast⟩:=(zero_or_succ A C (p2 (A.succ n))).resolve_left hne
 let f:DFormula:=.eq (.var 0) (.succ (.var 1))
 let ρ:A.Env:=fun _=>A.zero
 obtain ⟨a,b,h⟩:=collect_internal E H B (expanded_induction A C)
   (fun k hk=>(zero_or_succ A C k).resolve_left hk) f ρ last (fun j _=>⟨A.succ j,rfl⟩)
 exact ⟨last,a,b,hLast.symm,fun j hj=>h j hj⟩

include P in
theorem enumEntryValid3498(n last a b j:A.α)(h:CandidateEnum3498 A P n last a b)(hj:ltP A j last):
 CandidateDomain3498 A P (beta E a b j) n:=by
 rw [h.entries j hj]
 apply (candidateDomainRange3498 A P _ _).mpr
 refine ⟨succ_pos A C _,?_⟩
 rw [←h.cutoff];exact (succLt3498 A P _ _).mpr hj

include P in
theorem enumComplete3498(n last a b x:A.α)(h:CandidateEnum3498 A P n last a b)(hx:CandidateDomain3498 A P x n):
 ∃j,ltP A j last∧beta E a b j=x∧∀k,ltP A k last→beta E a b k=x→k=j:=by
 obtain ⟨hpos,hlt⟩:=(candidateDomainRange3498 A P _ _).mp hx
 obtain ⟨j,hx'⟩:=(zero_or_succ A C x).resolve_left (((strictPA3085 A P _ _).mpr hpos).2.symm)
 have hj:ltP A j last:=by
   apply (succLt3498 A P _ _).mp
   rw [←hx',h.cutoff];exact hlt
 refine ⟨j,hj,(h.entries j hj).trans hx'.symm,?_⟩
 intro k hk he
 exact (C).inj _ _ ((h.entries k hk).symm.trans (he.trans hx'))

theorem enumAdjacent3498(n last a b j:A.α)(h:CandidateEnum3498 A P n last a b)(hj:ltP A (A.succ j) last):
 beta E a b (A.succ j)=A.succ (beta E a b j):=by
 rw [h.entries _ hj,h.entries j (lt_trans A C _ _ _ (lt_self_succ A C _) hj)]

-- Exact stage coverage when at most s candidate checks are paid.
-- Index j<s corresponds to actual numeric word j+1<=s; reaching
-- cutoff means every width<=n candidate has been visited.
include P in
theorem stageCoverage3498(n last a b s x:A.α)(h:CandidateEnum3498 A P n last a b):
 (∃j,ltP A j last∧ltP A j s∧beta E a b j=x)↔
 CandidateDomain3498 A P x n∧leP A x s:=by
 constructor
 · rintro ⟨j,hj,hs,he⟩
   have hJ:A.succ j=x:=(h.entries j hj).symm.trans he
   exact ⟨he ▸ enumEntryValid3498 A P n last a b j h hj,by rw [←hJ];exact (succ_le_lt A C _ _).mpr hs⟩
 · rintro ⟨hx,hs⟩
   obtain ⟨j,hj,he,_⟩:=enumComplete3498 A P n last a b x h hx
   have hJ:A.succ j=x:=(h.entries j hj).symm.trans he
   exact ⟨j,hj,(succ_le_lt A C _ _).mp (hJ.symm ▸ hs),he⟩

include P in
theorem stageExhaustive3498(n last a b s:A.α)(h:CandidateEnum3498 A P n last a b):
 (∀x,CandidateDomain3498 A P x n→∃j,ltP A j last∧ltP A j s∧beta E a b j=x)↔leP A last s:=by
 constructor
 · intro hAll
   have hp:ltP A A.zero last:=by
     by_contra hn
     have hz:last=A.zero:=le_antisymm A C _ _ (not_lt_le A C _ _ hn) (zero_le A C _)
     have h1:p2 (A.succ n)=oneA A:=h.cutoff.symm.trans (congrArg A.succ hz)
     have hm:leP A (p2 (A.succ A.zero)) (p2 (A.succ n)):=
       powTwoMono3498 A P _ _ (by obtain ⟨d,hd⟩:=zero_le A C n;exact ⟨d,by rw [succ_add A C,hd]⟩)
     rw [h1,power_succ,power_zero] at hm
     change leP A (A.mul (twoA A) (A.succ A.zero)) (oneA A) at hm
     rw [mul_one A C] at hm
     exact lt_not_le A C _ _ (lt_self_succ A C (oneA A)) hm
   have hlast:CandidateDomain3498 A P last n:=
     (candidateDomainRange3498 A P _ _).mpr ⟨hp,by rw [←h.cutoff];exact lt_self_succ A C _⟩
   exact ((stageCoverage3498 A P n last a b s last h).mp (hAll last hlast)).2
 · intro hs x hx
   obtain ⟨j,hj,he,_⟩:=enumComplete3498 A P n last a b x h hx
   exact ⟨j,hj,lt_le_trans A C _ _ _ hj hs,he⟩
#print axioms succLt3498
#print axioms enumExists3498
#print axioms enumEntryValid3498
#print axioms enumComplete3498
#print axioms enumAdjacent3498
#print axioms stageCoverage3498
#print axioms stageExhaustive3498
end ATG.PAResearch.L3498
