import OuterCoverage3482
namespace ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem rawHitPrefix3482(F m d L w:A.α):
 ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F m) d L) w L↔
 RawHitI M (RawWindowCode M (GlobalRawCode M F m) d L) (fun j=>(M).bit j w):=by
 constructor
 · rintro ⟨j,a,p,_,hl,hv⟩;exact ⟨j,a,p,hl,hv⟩
 · rintro ⟨j,a,p,hl,hv⟩
   have hlt:ltP A j L:=by rcases hl.1 with h|h <;> exact (strictPA3085 A P _ _).mp h.2.1
   exact ⟨j,a,p,hlt,hl,hv⟩

def BadClause3482(a b F m w j:A.α):Prop:=
 ∃L,ActualClause3474 A P F m (beta E a b j) L∧
 ¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a b j) L) (fun t=>(M).bit t w)
def badEnv3482(A:Arithmetic.{0})(a b F m w:A.α):A.Env:=
 fun i=>if i=0 then a else if i=1 then b else if i=2 then F else if i=3 then m else w
-- [j,a,b,F,m,w], bind d and L.
def badD3482:DFormula:=.ex (dand (dbeta (.var 2) (.var 3) (.var 1) (.var 0))
 (.ex (dand (actualClauseD3474 (.var 1) (.var 0) (.var 6) (.var 5))
   (.neg (prefixHitApp3101 (.var 0) (.var 7) (.var 1) (.var 0) (.var 6) (.var 5))))))

theorem badExact3482(a b F m w j:A.α):
 feval E (Arithmetic.push j (badEnv3482 A a b F m w)) badD3482↔BadClause3482 A P a b F m w j:=by
 unfold badD3482 BadClause3482
 change (∃d,feval E (Arithmetic.push d (Arithmetic.push j (badEnv3482 A a b F m w))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
 change (∃d,d=beta E a b j∧(∃L,feval E (Arithmetic.push L (Arithmetic.push d (Arithmetic.push j (badEnv3482 A a b F m w)))) (dand _ _)))↔_
 constructor
 · rintro ⟨d,rfl,L,h⟩
   rw [Arithmetic.dand_eval,actualClauseExact3474 A P] at h
   obtain ⟨hL,hNeg⟩:=h
   change ¬feval E _ (prefixHitApp3101 _ _ _ _ _ _) at hNeg
   rw [prefixHitAppExact3101 A P] at hNeg
   exact ⟨L,hL,fun hh=>hNeg ((rawHitPrefix3482 A P F m _ L w).mpr hh)⟩
 · rintro ⟨L,hL,hNeg⟩
   refine ⟨_,rfl,L,?_⟩
   rw [Arithmetic.dand_eval,actualClauseExact3474 A P]
   refine ⟨hL,?_⟩
   change ¬feval E _ (prefixHitApp3101 _ _ _ _ _ _)
   rw [prefixHitAppExact3101 A P]
   exact fun hh=>hNeg ((rawHitPrefix3482 A P F m _ L w).mp hh)

def beforeBadD3482:DFormula:=
 dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var (i+1)) badD3482))
theorem beforeBadExact3482(a b F m w k:A.α):
 feval E (Arithmetic.push k (badEnv3482 A a b F m w)) beforeBadD3482↔
 ∀j,ltP A j k→¬BadClause3482 A P a b F m w j:=by
 unfold beforeBadD3482
 rw [Arithmetic.dallBelow_eval E H]
 have he(j:A.α):Arithmetic.envT E (Arithmetic.push j (Arithmetic.push k (badEnv3482 A a b F m w)))
       (fun i=>if i=0 then .var 0 else .var (i+1))=Arithmetic.push j (badEnv3482 A a b F m w):=by
   funext i;cases i <;> rfl
 constructor
 · intro h j hj hb
   have hh:=h j hj
   change ¬feval E _ (substF _ badD3482) at hh
   rw [Arithmetic.substF_eval,he] at hh
   exact hh ((badExact3482 A P a b F m w j).mpr hb)
 · intro h j hj
   change ¬feval E _ (substF _ badD3482)
   rw [Arithmetic.substF_eval,he]
   exact fun hh=>h j hj ((badExact3482 A P a b F m w j).mp hh)

include P in
theorem leastMiss3482(a b F m w K:A.α)(hBad:BadClause3482 A P a b F m w K):
 ∃k,leP A k K∧BadClause3482 A P a b F m w k∧∀j,ltP A j k→¬BadClause3482 A P a b F m w j:=by
 classical
 by_contra h
 let ρ:=badEnv3482 A a b F m w
 -- Literal prefix induction, including the exterior bound K as a fixed parameter
 -- is avoided by obtaining a least globally and comparing with given K.
 have hNo:¬∃k,BadClause3482 A P a b F m w k∧∀j,ltP A j k→¬BadClause3482 A P a b F m w j:=by
   rintro ⟨k,hk,hpre⟩
   have hle:leP A k K:=not_lt_le A C _ _ (fun hlt=>hpre K hlt hBad)
   exact h ⟨k,hle,hk,hpre⟩
 have hb:feval E (Arithmetic.push A.zero ρ) beforeBadD3482:=
   (beforeBadExact3482 A P a b F m w _).mpr (fun j hj=>False.elim (not_lt_zero A C j hj))
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) beforeBadD3482):
   feval E (Arithmetic.push (A.succ k) ρ) beforeBadD3482:=by
   apply (beforeBadExact3482 A P a b F m w _).mpr
   intro j hj
   rcases (lt_succ_cases A C _ _).mp hj with hl|he
   · exact (beforeBadExact3482 A P a b F m w _).mp hk j hl
   · subst j;exact fun hh=>hNo ⟨k,hh,(beforeBadExact3482 A P a b F m w k).mp hk⟩
 exact (beforeBadExact3482 A P a b F m w _).mp
   (expanded_induction A C beforeBadD3482 ρ hb hs (A.succ K)) K (lt_self_succ A C _) hBad

#print axioms rawHitPrefix3482
#print axioms badExact3482
#print axioms beforeBadExact3482
#print axioms leastMiss3482
end ATG.PAResearch.L3482
