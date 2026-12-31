import Roster3466
namespace ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "B" => expanded_beta A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- [k,c,oa,ob,na,nb,pa,pb,w,F,m,start,L] plus d binder.
-- Actual historical prefix hit at successor of beta cursor.
def hitPrefixD3466:DFormula:=.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
    (prefixHitApp3101 (.succ (.var 0)) (.var 9) (.var 12) (.var 13) (.var 11) (.var 10)))
-- Same free vars; bind j,name,pol.
def hitRosterD3466:DFormula:=.ex (.ex (.ex (dand (dlt (.var 2) (.var 3))
    (dand (dbeta (.var 7) (.var 8) (.var 2) (.var 1))
      (dand (dbeta (.var 9) (.var 10) (.var 2) (.var 0))
        (iff3101 (bitD (.var 11) (.var 1)) (eqNum3101 (.var 0) 1)))))))
def hitCompareD3466:DFormula:=.imp (dle (.var 0) (.var 1)) (iff3101 hitPrefixD3466 hitRosterD3466)
def hitEnv3466(A:Arithmetic.{0})(g:GrammarRoster3458 A)(w F m start L:A.α):A.Env:=
  Arithmetic.push g.count (Arithmetic.push g.offsetA (Arithmetic.push g.offsetB
    (Arithmetic.push g.nameA (Arithmetic.push g.nameB (Arithmetic.push g.polA
    (Arithmetic.push g.polB (Arithmetic.push w (cursorEnv3466 A F m start L))))))))

def RosterHit3466(g:GrammarRoster3458 A)(w k:A.α):Prop:=
  ∃j,ltP A j k∧((M).bit (name3458 A P g j) w↔pol3458 A P g j=(M).one)

theorem hitPrefixExact3466(g:GrammarRoster3458 A)(w F m start L k:A.α):
  feval E (Arithmetic.push k (hitEnv3466 A g w F m start L)) hitPrefixD3466↔
  ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) w (A.succ (offset3458 A P g k)):=by
  unfold hitPrefixD3466
  change (∃d,feval E (Arithmetic.push d (Arithmetic.push k (hitEnv3466 A g w F m start L))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,prefixHitAppExact3101 A P]
  change (∃d,d=offset3458 A P g k∧ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) w (A.succ d))↔_
  constructor
  · rintro ⟨d,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

theorem hitRosterExact3466(g:GrammarRoster3458 A)(w F m start L k:A.α):
  feval E (Arithmetic.push k (hitEnv3466 A g w F m start L)) hitRosterD3466↔RosterHit3466 A P g w k:=by
  unfold hitRosterD3466 RosterHit3466
  change (∃j a p,feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push j (Arithmetic.push k (hitEnv3466 A g w F m start L))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dbeta_eval E H]
  have h(j a p:A.α):feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push j (Arithmetic.push k (hitEnv3466 A g w F m start L))))) (iff3101 (bitD (.var 11) (.var 1)) (eqNum3101 (.var 0) 1))↔((M).bit a w↔p=(M).one):=by
    unfold iff3101
    rw [Arithmetic.dand_eval]
    change ((feval E _ (bitD _ _)→feval E _ (eqNum3101 _ _))∧(feval E _ (eqNum3101 _ _)→feval E _ (bitD _ _)))↔_
    rw [bitD_internal E H (expanded_half A C),eqNumEval3101 A P,←oneNum3370 A P]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  simp only [h]
  change (∃j a p,ltP A j k∧a=name3458 A P g j∧p=pol3458 A P g j∧((M).bit a w↔p=(M).one))↔_
  constructor
  · rintro ⟨j,a,p,hj,rfl,rfl,h⟩;exact ⟨j,hj,h⟩
  · rintro ⟨j,hj,h⟩;exact ⟨j,_,_,hj,rfl,rfl,h⟩

theorem hitCompareExact3466(g:GrammarRoster3458 A)(w F m start L k:A.α):
  feval E (Arithmetic.push k (hitEnv3466 A g w F m start L)) hitCompareD3466↔
    (leP A k g.count→(ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) w (A.succ (offset3458 A P g k))↔RosterHit3466 A P g w k)):=by
  unfold hitCompareD3466
  change (feval E _ (dle _ _)→feval E _ (iff3101 _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ hitPrefixD3466→feval E _ hitRosterD3466)∧(feval E _ hitRosterD3466→feval E _ hitPrefixD3466))↔_
  rw [hitPrefixExact3466 A P,hitRosterExact3466 A P]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include P in
theorem rosterPrefixHit3466(g:GrammarRoster3458 A)(w F m start L width k:A.α)
  (hg:GrammarRosterGood3458 A P g F m start L width)
  (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
  (hk:leP A k g.count):
  ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) w (A.succ (offset3458 A P g k))↔RosterHit3466 A P g w k:=by
  let ρ:=hitEnv3466 A g w F m start L
  let Q:=RawWindowCode M (GlobalRawCode M F m) start L
  obtain ⟨endp,hEnd,hOpen,hClose,_⟩:=hGrammar.2
  have hbase:feval E (Arithmetic.push A.zero ρ) hitCompareD3466:=by
    apply (hitCompareExact3466 A P g w F m start L _).mpr
    intro _
    rw [hg.first]
    constructor
    · rintro ⟨i,a,p,hi,hl,hv⟩
      have hz: i=A.zero:=le_antisymm A C _ _ ((lt_succ_le A C _ _).mp hi) (zero_le A C _)
      subst i
      exfalso
      rcases hl.1 with h|h
      · have he:=hGrammar.1.2.2 _ _ _ hOpen h.2
        rw [numNV3085 A P] at he
        have hh:0=3:=numInj2981 A P he;omega
      · have he:=hGrammar.1.2.2 _ _ _ hOpen h.2
        rw [numNV3085 A P] at he
        have hh:0=2:=numInj2981 A P he;omega
    · rintro ⟨j,hj,_⟩
      exact False.elim (not_lt_zero A C j hj)
  have hstep(i:A.α)(hi:feval E (Arithmetic.push i ρ) hitCompareD3466):
    feval E (Arithmetic.push (A.succ i) ρ) hitCompareD3466:=by
    apply (hitCompareExact3466 A P g w F m start L _).mpr
    intro hle
    have hlt:ltP A i g.count:=(succ_le_lt A C _ _).mp hle
    have ih:ClausePrefixHit3093 A P Q w (A.succ (offset3458 A P g i))↔RosterHit3466 A P g w i:=
      (hitCompareExact3466 A P g w F m start L i).mp hi (lt_le A _ _ hlt)
    have hAdv:A.succ (offset3458 A P g (A.succ i))=A.succ (literalEnd3093 A (A.succ (offset3458 A P g i)) (name3458 A P g i)):=by
      rw [hg.advances i hlt];unfold literalEnd3093
      rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show N 0=A.zero from rfl,succ_add A C]
      simp only [(C).addS,(C).add0]
    rw [hAdv,clausePrefixUpdate3093 A P Q w _ _ _ hGrammar.1.2.2 (hg.literals i hlt),ih]
    constructor
    · rintro (⟨j,hj,hv⟩|hv)
      · exact ⟨j,lt_trans A C _ _ _ hj (lt_self_succ A C _),hv⟩
      · exact ⟨i,lt_self_succ A C _,hv⟩
    · rintro ⟨j,hj,hv⟩
      rcases (lt_succ_cases A C _ _).mp hj with hlt|rfl
      · exact Or.inl ⟨j,hlt,hv⟩
      · exact Or.inr hv
  exact (hitCompareExact3466 A P g w F m start L k).mp
    (expanded_induction A C hitCompareD3466 ρ hbase hstep k) hk

#print axioms hitPrefixExact3466
#print axioms hitRosterExact3466
#print axioms hitCompareExact3466
#print axioms rosterPrefixHit3466
end ATG.PAResearch.L3466
