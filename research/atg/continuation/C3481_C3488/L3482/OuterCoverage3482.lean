import OuterPrefix3482
namespace ATG.PAResearch.L3482
open ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def outerCoverEnv3482(A:Arithmetic.{0})(g:GrammarRoster3458 A)(target:A.α):A.Env:=
  fun i=>if i=0 then g.count else if i=1 then g.offsetA else if i=2 then g.offsetB else target
-- [k,count,oa,ob,target].
def beforeOuterD3482:DFormula:=.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
  (dlt (.var 5) (.var 0)))
def coveredOuterD3482:DFormula:=.ex (.ex (dand (dlt (.var 1) (.var 2))
  (dand (dbeta (.var 4) (.var 5) (.var 1) (.var 0)) (.eq (.var 6) (.var 0)))))
def coverOuterD3482:DFormula:=.imp (dle (.var 0) (.var 1)) (iff3101 beforeOuterD3482 coveredOuterD3482)
theorem beforeOuterExact3482(g:GrammarRoster3458 A)(target k:A.α):
  feval E (Arithmetic.push k (outerCoverEnv3482 A g target)) beforeOuterD3482↔ltP A target (offset3458 A P g k):=by
  unfold beforeOuterD3482
  change (∃d,feval E (Arithmetic.push d (Arithmetic.push k (outerCoverEnv3482 A g target))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H]
  change (∃d,d=offset3458 A P g k∧ltP A target d)↔_
  constructor
  · rintro ⟨d,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩
theorem coveredOuterExact3482(g:GrammarRoster3458 A)(target k:A.α):
  feval E (Arithmetic.push k (outerCoverEnv3482 A g target)) coveredOuterD3482↔
  ∃j,ltP A j k∧target=offset3458 A P g j:=by
  unfold coveredOuterD3482
  change (∃j d,feval E (Arithmetic.push d (Arithmetic.push j (Arithmetic.push k (outerCoverEnv3482 A g target)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H]
  change (∃j d,ltP A j k∧d=offset3458 A P g j∧target=d)↔_
  constructor
  · rintro ⟨j,d,hj,rfl,h⟩;exact ⟨j,hj,h⟩
  · rintro ⟨j,hj,h⟩;exact ⟨j,_,hj,rfl,h⟩
theorem coverOuterExact3482(g:GrammarRoster3458 A)(target k:A.α):
  feval E (Arithmetic.push k (outerCoverEnv3482 A g target)) coverOuterD3482↔
  (leP A k g.count→(ltP A target (offset3458 A P g k)↔∃j,ltP A j k∧target=offset3458 A P g j)):=by
  unfold coverOuterD3482
  change (feval E _ (dle _ _)→feval E _ (iff3101 _ _))↔_
  rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
  unfold iff3101;rw [Arithmetic.dand_eval]
  change ((feval E _ beforeOuterD3482→feval E _ coveredOuterD3482)∧(feval E _ coveredOuterD3482→feval E _ beforeOuterD3482))↔_
  rw [beforeOuterExact3482 A P,coveredOuterExact3482 A P]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include P in
theorem outerPrefixCovered3482(g:GrammarRoster3458 A)(F m target L k:A.α)
 (h0:offset3458 A P g A.zero=A.zero)
 (hedges:∀j,ltP A j g.count→∃K,ActualClause3474 A P F m (offset3458 A P g j) K∧offset3458 A P g (A.succ j)=A.add (offset3458 A P g j) K)
 (hTarget:ActualClause3474 A P F m target L)
 (hk:leP A k g.count):
 ltP A target (offset3458 A P g k)↔∃j,ltP A j k∧target=offset3458 A P g j:=by
 let ρ:=outerCoverEnv3482 A g target
 have hb:feval E (Arithmetic.push A.zero ρ) coverOuterD3482:=by
   apply (coverOuterExact3482 A P g target _).mpr
   intro _
   rw [h0]
   constructor
   · intro hh;exact False.elim (not_lt_zero A C target hh)
   · rintro ⟨j,hj,_⟩;exact False.elim (not_lt_zero A C j hj)
 have hs(i:A.α)(hi:feval E (Arithmetic.push i ρ) coverOuterD3482):
   feval E (Arithmetic.push (A.succ i) ρ) coverOuterD3482:=by
   apply (coverOuterExact3482 A P g target _).mpr
   intro hle
   have hlt:ltP A i g.count:=(succ_le_lt A C _ _).mp hle
   let d:=offset3458 A P g i
   have ih:ltP A target d↔∃j,ltP A j i∧target=offset3458 A P g j:=
     (coverOuterExact3482 A P g target i).mp hi (lt_le A _ _ hlt)
   obtain ⟨K,hK,hAdv⟩:=hedges i hlt
   rw [hAdv]
   have hD:ltP A d (A.add d K):=by
     obtain ⟨v,hv⟩:=hK.1;rw [zero_add A C] at hv;exact ⟨v,by rw [hv]⟩
   constructor
   · intro ht
     rcases trichotomy A C target d with h|h|h
     · obtain ⟨j,hj,he⟩:=ih.mp h
       exact ⟨j,lt_trans A C _ _ _ hj (lt_self_succ A C _),he⟩
     · exact ⟨i,lt_self_succ A C _,h⟩
     · have hd:=clauseDisjoint3093 A P _ d K target L hK.2.2 hTarget.2.2 h
       exact False.elim (lt_not_le A C _ _ ht hd)
   · rintro ⟨j,hj,he⟩
     rcases (lt_succ_cases A C _ _).mp hj with hj|rfl
     · exact lt_trans A C _ _ _ (ih.mpr ⟨j,hj,he⟩) hD
     · rw [he];exact hD
 exact (coverOuterExact3482 A P g target k).mp (expanded_induction A C coverOuterD3482 ρ hb hs k) hk

include P in
theorem outerCovered3482(F m count a b target L:A.α)
 (h0:beta E a b A.zero=A.zero)(hEnd:beta E a b count=m)
 (hedges:∀j,ltP A j count→∃K,ActualClause3474 A P F m (beta E a b j) K∧beta E a b (A.succ j)=A.add (beta E a b j) K)
 (hTarget:ActualClause3474 A P F m target L):
 ∃j,ltP A j count∧target=beta E a b j:=by
 let g:GrammarRoster3458 A:=⟨count,a,b,A.zero,A.zero,A.zero,A.zero⟩
 have hLt:ltP A target (A.add target L):=by
   obtain ⟨v,hv⟩:=hTarget.1;rw [zero_add A C] at hv;exact ⟨v,by rw [hv]⟩
 have hlt:ltP A target (offset3458 A P g count):=by
   change ltP A target (beta E a b count)
   rw [hEnd];exact lt_le_trans A C _ _ _ hLt hTarget.2.1
 exact (outerPrefixCovered3482 A P g F m target L count h0 hedges hTarget (le_refl A C _)).mp hlt

#print axioms beforeOuterExact3482
#print axioms coveredOuterExact3482
#print axioms coverOuterExact3482
#print axioms outerPrefixCovered3482
#print axioms outerCovered3482
end ATG.PAResearch.L3482
