import StageBound3596
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000


open Arithmetic (beta)
-- Actual arithmetic history for repeated quotient and physical elapsed time.
def historyStepD3604:DFormula:=.ex (.ex (.ex (.ex (.ex
 (dand (dbeta (.var 9) (.var 8) (.var 5) (.var 4))
 (dand (dbeta (.var 9) (.var 8) (.succ (.var 5)) (.var 3))
 (dand (dbeta (.var 7) (.var 6) (.var 5) (.var 2))
 (dand (dbeta (.var 7) (.var 6) (.succ (.var 5)) (.var 1))
 (dand (.eq (.var 4) (.add (.mul (.var 12) (.var 3)) (.var 0)))
 (dand (dlt (.var 0) (.var 12))
 (.eq (.var 1) (.add (.var 2) (.add (nTerm3101 5) (.add (.mul (nTerm3101 3) (.var 4)) (.mul (nTerm3101 3) (.var 3))))))))))))))))
def historyD3604:DFormula:=.ex (.ex (.ex (.ex
 (dand (dbeta (.var 3) (.var 2) .zero (.var 5))
 (dand (dbeta (.var 1) (.var 0) .zero .zero)
  (.all (.imp (dlt (.var 0) (.var 5)) historyStepD3604)))))))
def historyEnv3604(x m:A.α):A.Env:=fun i=>if i=0 then x else m
def HistBody3604(k x m a b c d:A.α):Prop:=
 beta E a b A.zero=x∧beta E c d A.zero=A.zero∧
 ∀j,ltP A j k→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r∧
   beta E c d (A.succ j)=A.add (beta E c d j) (roundCost3532 A P (beta E a b j) (beta E a b (A.succ j)))
include P in
theorem historyStepExact3604(ρ:A.Env):
 feval E ρ historyStepD3604↔
 ∃r,DivRel A (beta E (ρ 4) (ρ 3) (ρ 0)) (ρ 7) (beta E (ρ 4) (ρ 3) (A.succ (ρ 0))) r∧
   beta E (ρ 2) (ρ 1) (A.succ (ρ 0))=A.add (beta E (ρ 2) (ρ 1) (ρ 0))
    (roundCost3532 A P (beta E (ρ 4) (ρ 3) (ρ 0)) (beta E (ρ 4) (ρ 3) (A.succ (ρ 0)))):=by
 unfold historyStepD3604
 change (∃u v t s r:A.α,feval E _ (dand _ _))↔_
 constructor
 · rintro ⟨u,v,t,s,r,h⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H] at h
   obtain ⟨hu,hv,ht,hs,he,hr,hcost⟩:=h
   change u=beta E (ρ 4) (ρ 3) (ρ 0) at hu
   change v=beta E (ρ 4) (ρ 3) (A.succ (ρ 0)) at hv
   change t=beta E (ρ 2) (ρ 1) (ρ 0) at ht
   change s=beta E (ρ 2) (ρ 1) (A.succ (ρ 0)) at hs
   change u=A.add (A.mul (ρ 7) v) r at he
   change ltP A r (ρ 7) at hr
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P] at hcost
   subst u;subst v;subst t;subst s
   exact ⟨r,⟨he,hr⟩,hcost⟩
 · rintro ⟨r,hd,hcost⟩
   refine ⟨beta E (ρ 4) (ρ 3) (ρ 0),beta E (ρ 4) (ρ 3) (A.succ (ρ 0)),beta E (ρ 2) (ρ 1) (ρ 0),beta E (ρ 2) (ρ 1) (A.succ (ρ 0)),r,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
   refine ⟨rfl,rfl,rfl,rfl,hd.1,hd.2,?_⟩
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P]
   exact hcost
include P in
theorem historyExact3604(k x m:A.α):
 feval E (Arithmetic.push k (historyEnv3604 A x m)) historyD3604↔
 ∃a b c d,HistBody3604 A P k x m a b c d:=by
 unfold historyD3604
 change (∃a b c d:A.α,feval E _ (dand _ _))↔_
 constructor
 · rintro ⟨a,b,c,d,h⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at h
   obtain ⟨hx,ht,hstep⟩:=h
   refine ⟨a,b,c,d,hx.symm,ht.symm,?_⟩
   intro j hj
   change ∀j:A.α,feval E _ (dlt _ _)→feval E _ historyStepD3604 at hstep
   have hh:=hstep j ((Arithmetic.dlt_eval E H _ _ _).mpr hj)
   exact (historyStepExact3604 A P _).mp hh
 · rintro ⟨a,b,c,d,hx,ht,hstep⟩
   refine ⟨a,b,c,d,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
   refine ⟨hx.symm,ht.symm,?_⟩
   change ∀j:A.α,feval E _ (dlt _ _)→feval E _ historyStepD3604
   intro j hj
   exact (historyStepExact3604 A P _).mpr (hstep j ((Arithmetic.dlt_eval E H _ _ _).mp hj))
include P in
theorem actualHistories3604(k x m:A.α)(hm:ltP A A.zero m):
 ∃a b c d,HistBody3604 A P k x m a b c d:=by
 let B:=expanded_beta A C
 let ρ:=historyEnv3604 A x m
 have hb:feval E (Arithmetic.push A.zero ρ) historyD3604:=by
   apply (historyExact3604 A P _ _ _).mpr
   obtain ⟨a,b,hx⟩:=B.singleton x
   obtain ⟨c,d,ht⟩:=B.singleton A.zero
   exact ⟨a,b,c,d,hx,ht,fun j hj=>False.elim (not_lt_zero A C _ hj)⟩
 have hs(j:A.α)(hj:feval E (Arithmetic.push j ρ) historyD3604):
    feval E (Arithmetic.push (A.succ j) ρ) historyD3604:=by
   apply (historyExact3604 A P _ _ _).mpr
   obtain ⟨a,b,c,d,hx,ht,hstep⟩:=(historyExact3604 A P _ _ _).mp hj
   obtain ⟨y,r,hd⟩:=div_exists A C (beta E a b j) m hm
   let t:=A.add (beta E c d j) (roundCost3532 A P (beta E a b j) y)
   obtain ⟨a',b',hOld,hNew⟩:=B.append a b j y
   obtain ⟨c',d',hOldT,hNewT⟩:=B.append c d j t
   refine ⟨a',b',c',d',?_,?_,?_⟩
   · rw [hOld _ (zero_le A C _),hx]
   · rw [hOldT _ (zero_le A C _),ht]
   · intro i hi
     rcases (lt_succ_cases A C i j).mp hi with hlt|he
     · obtain ⟨r,hd,hc⟩:=hstep i hlt
       rw [hOld _ (lt_le A _ _ hlt),hOld _ ((succ_le_lt A C _ _).mpr hlt),
           hOldT _ (lt_le A _ _ hlt),hOldT _ ((succ_le_lt A C _ _).mpr hlt)]
       exact ⟨r,hd,hc⟩
     · subst i
       change beta E a' b' (A.succ j)=y at hNew
       change beta E c' d' (A.succ j)=t at hNewT
       rw [hOld _ (le_refl A C _),hOldT _ (le_refl A C _),hNew,hNewT]
       exact ⟨r,hd,rfl⟩
 exact (historyExact3604 A P _ _ _).mp (expanded_induction A C historyD3604 ρ hb hs k)
#print axioms historyStepExact3604
#print axioms historyExact3604
#print axioms actualHistories3604
end ATG.PAResearch.D3604
