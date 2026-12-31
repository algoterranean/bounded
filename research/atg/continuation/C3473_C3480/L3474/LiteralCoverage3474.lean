import AffineSchedule3474
namespace ATG.PAResearch.L3474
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

def coverEnv3474(A:Arithmetic.{0})(g:GrammarRoster3458 A)(target:A.α):A.Env:=
  fun i=>if i=0 then g.count else if i=1 then g.offsetA else if i=2 then g.offsetB else target
-- [k,count,oa,ob,target].
def beforeD3474:DFormula:=.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
  (dlt (.var 5) (.succ (.var 0))))
def coveredD3474:DFormula:=.ex (.ex (dand (dlt (.var 1) (.var 2))
  (dand (dbeta (.var 4) (.var 5) (.var 1) (.var 0)) (.eq (.var 6) (.succ (.var 0))))))
def coverD3474:DFormula:=.imp (dle (.var 0) (.var 1)) (iff3101 beforeD3474 coveredD3474)
theorem beforeExact3474(g:GrammarRoster3458 A)(target k:A.α):
  feval E (Arithmetic.push k (coverEnv3474 A g target)) beforeD3474↔ltP A target (A.succ (offset3458 A P g k)):=by
  unfold beforeD3474
  change (∃d,feval E (Arithmetic.push d (Arithmetic.push k (coverEnv3474 A g target))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H]
  change (∃d,d=offset3458 A P g k∧ltP A target (A.succ d))↔_
  constructor
  · rintro ⟨d,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩
theorem coveredExact3474(g:GrammarRoster3458 A)(target k:A.α):
  feval E (Arithmetic.push k (coverEnv3474 A g target)) coveredD3474↔
  ∃j,ltP A j k∧target=A.succ (offset3458 A P g j):=by
  unfold coveredD3474
  change (∃j d,feval E (Arithmetic.push d (Arithmetic.push j (Arithmetic.push k (coverEnv3474 A g target)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H]
  change (∃j d,ltP A j k∧d=offset3458 A P g j∧target=A.succ d)↔_
  constructor
  · rintro ⟨j,d,hj,rfl,h⟩;exact ⟨j,hj,h⟩
  · rintro ⟨j,hj,h⟩;exact ⟨j,_,hj,rfl,h⟩
theorem coverExact3474(g:GrammarRoster3458 A)(target k:A.α):
  feval E (Arithmetic.push k (coverEnv3474 A g target)) coverD3474↔
  (leP A k g.count→(ltP A target (A.succ (offset3458 A P g k))↔∃j,ltP A j k∧target=A.succ (offset3458 A P g j))):=by
  unfold coverD3474
  change (feval E _ (dle _ _)→feval E _ (iff3101 _ _))↔_
  rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
  unfold iff3101;rw [Arithmetic.dand_eval]
  change ((feval E _ beforeD3474→feval E _ coveredD3474)∧(feval E _ coveredD3474→feval E _ beforeD3474))↔_
  rw [beforeExact3474 A P,coveredExact3474 A P]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include P in
theorem literalPrefixCovered3474(g:GrammarRoster3458 A)(F m start L width target a p k:A.α)
 (hg:GrammarRosterGood3458 A P g F m start L width)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
 (hTarget:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) target a p)
 (hk:leP A k g.count):
 ltP A target (A.succ (offset3458 A P g k))↔∃j,ltP A j k∧target=A.succ (offset3458 A P g j):=by
 let Q:=RawWindowCode M (GlobalRawCode M F m) start L
 let ρ:=coverEnv3474 A g target
 obtain ⟨ep,hEnd,hOpen,hClose,_⟩:=hGrammar.2
 have hb:feval E (Arithmetic.push A.zero ρ) coverD3474:=by
   apply (coverExact3474 A P g target _).mpr
   intro _
   rw [hg.first]
   constructor
   · intro hh
     have hz:target=A.zero:=le_antisymm A C _ _ ((lt_succ_le A C _ _).mp hh) (zero_le A C _)
     subst target
     exfalso
     rcases hTarget.1 with h|h
     · have he:=hGrammar.1.2.2 _ _ _ hOpen h.2
       rw [numNV3085 A P] at he
       have hh:0=3:=numInj2981 A P he;omega
     · have he:=hGrammar.1.2.2 _ _ _ hOpen h.2
       rw [numNV3085 A P] at he
       have hh:0=2:=numInj2981 A P he;omega
   · rintro ⟨j,hj,_⟩
     exact False.elim (not_lt_zero A C j hj)
 have hs(i:A.α)(hi:feval E (Arithmetic.push i ρ) coverD3474):
   feval E (Arithmetic.push (A.succ i) ρ) coverD3474:=by
   apply (coverExact3474 A P g target _).mpr
   intro hle
   have hlt:ltP A i g.count:=(succ_le_lt A C _ _).mp hle
   have ih:ltP A target (A.succ (offset3458 A P g i))↔∃j,ltP A j i∧target=A.succ (offset3458 A P g j):=
     (coverExact3474 A P g target i).mp hi (lt_le A _ _ hlt)
   let u:=A.succ (offset3458 A P g i)
   let v:=name3458 A P g i
   have hAdv:A.succ (offset3458 A P g (A.succ i))=A.succ (literalEnd3093 A u v):=by
     rw [hg.advances i hlt];unfold literalEnd3093 u v
     rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show N 0=A.zero from rfl,succ_add A C]
     simp only [(C).addS,(C).add0]
   rw [hAdv]
   have hU:ltP A u (A.succ (literalEnd3093 A u v)):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
   constructor
   · intro ht
     rcases trichotomy A C target u with h|h|h
     · obtain ⟨j,hj,he⟩:=ih.mp h
       exact ⟨j,lt_trans A C _ _ _ hj (lt_self_succ A C _),he⟩
     · exact ⟨i,lt_self_succ A C _,h⟩
     · have hdis:=literalDisjoint3093 A P Q u v (pol3458 A P g i) target a p hGrammar.1.2.2 (hg.literals i hlt) hTarget h
       exact False.elim (lt_not_le A C _ _ hdis ((lt_succ_le A C _ _).mp ht))
   · rintro ⟨j,hj,he⟩
     rcases (lt_succ_cases A C _ _).mp hj with hj|rfl
     · exact lt_trans A C _ _ _ (ih.mpr ⟨j,hj,he⟩) hU
     · exact he ▸ hU
 exact (coverExact3474 A P g target k).mp (expanded_induction A C coverD3474 ρ hb hs k) hk

include P in
theorem literalCovered3474(g:GrammarRoster3458 A)(F m start L width target a p:A.α)
 (hg:GrammarRosterGood3458 A P g F m start L width)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
 (hTarget:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) target a p):
 ∃j,ltP A j g.count∧target=A.succ (offset3458 A P g j)∧a=name3458 A P g j∧p=pol3458 A P g j:=by
 obtain ⟨ep,hEnd,_,hClose,_⟩:=hGrammar.2
 have hc:=closeUnique3466 A P F m start L _ ep hGrammar hEnd hg.close
 have hClose':RawWindowCode M (GlobalRawCode M F m) start L ep (nv M 1):=by
   rw [numNV3085 A P,←oneNum3370 A P];exact hClose
 have he:=literalEndBound3466 A P F m start L ep target a p hGrammar hEnd hClose' hTarget
 have hlt:ltP A target (A.succ (offset3458 A P g g.count)):=by rw [hc];exact le_lt_trans A C _ _ _ (add_ge_left A _ _) he
 obtain ⟨j,hj,hjEq⟩:=(literalPrefixCovered3474 A P g F m start L width target a p g.count hg hGrammar hTarget (le_refl A C _)).mp hlt
 have hh:=literalNameUnique3093 A P _ target a p (name3458 A P g j) (pol3458 A P g j) hGrammar.1.2.2 hTarget (hjEq ▸ hg.literals j hj)
 exact ⟨j,hj,hjEq,hh.1,hh.2⟩

include P in
theorem rosterCap3464(g:GrammarRoster3458 A)(F m start L width:A.α)
 (hg:GrammarRosterGood3458 A P g F m start L width)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L)):
 (∃j,ltP A j g.count∧A.succ (name3458 A P g j)=width)↔
 (∃i a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) i a p∧A.succ a=width):=by
 constructor
 · rintro ⟨j,hj,h⟩;exact ⟨_,_,_,hg.literals j hj,h⟩
 · rintro ⟨i,a,p,hl,h⟩
   obtain ⟨j,hj,_,ha,_⟩:=literalCovered3474 A P g F m start L width i a p hg hGrammar hl
   exact ⟨j,hj,ha ▸ h⟩
#print axioms beforeExact3474
#print axioms coveredExact3474
#print axioms coverExact3474
#print axioms literalPrefixCovered3474
#print axioms literalCovered3474
#print axioms rosterCap3464
end ATG.PAResearch.L3474
