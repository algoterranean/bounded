import Narrow2645
namespace ATG.PAResearch.L3093
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- Literal paid prefix for linear numerical prefix sum.
-- Free k0, parameters from 1 onward. Introduce a,c; universal i<k
-- then existential child value v, previous accumulator p, next accumulator w.
def sumChildMap3093 : TS
  | 0=>.var 2
  | 1=>.var 3
  | j+2=>.var (j+7)

def sumBody3093 (f:DFormula) : DFormula :=
  dand (dbeta (.var 1) (.var 0) .zero .zero)
    (dallBelow (.var 2) (.ex (.ex (.ex
      (dand (dand (substF sumChildMap3093 f)
        (dand (dbeta (.var 5) (.var 4) (.var 3) (.var 1))
              (dbeta (.var 5) (.var 4) (.succ (.var 3)) (.var 0))))
        (.eq (.var 0) (.add (.var 1) (.var 2))))))))

def sumPrefixD3093 (f:DFormula):DFormula:=.ex (.ex (sumBody3093 f))

def SumHist3093 (f:DFormula) (ρ:A.Env) (k a c:A.α):Prop :=
  beta E a c A.zero=A.zero ∧
  ∀i,ltP A i k→∃v,feval E (push v (push i ρ)) f ∧
    beta E a c (A.succ i)=A.add (beta E a c i) v

theorem sumBody3093_eval (f:DFormula) (ρ:A.Env) (k a c:A.α) :
    feval E (push c (push a (push k ρ))) (sumBody3093 f) ↔ SumHist3093 A P f ρ k a c := by
  unfold sumBody3093 SumHist3093
  rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨v,p,w,hh⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hh
    have hm:Arithmetic.envT E (push w (push p (push v (push i (push c (push a (push k ρ))))))) sumChildMap3093=push v (push i ρ):=by
      funext j;rcases j with _|_|j <;> rfl
    rw [hm] at hh
    have hp:p=beta E a c i:=hh.1.2.1
    have hw:w=beta E a c (A.succ i):=hh.1.2.2
    have hstep:w=A.add p v:=hh.2
    exact ⟨v,hh.1.1,hw.symm.trans (hstep.trans (congrArg (fun x=>A.add x v) hp))⟩
  · rintro ⟨h0,h⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨v,hv,hstep⟩:=h i hi
    refine ⟨v,beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    have hm:Arithmetic.envT E (push (beta E a c (A.succ i)) (push (beta E a c i) (push v (push i (push c (push a (push k ρ))))))) sumChildMap3093=push v (push i ρ):=by
      funext j;rcases j with _|_|j <;> rfl
    rw [hm]
    exact ⟨⟨hv,⟨rfl,rfl⟩⟩,hstep⟩

theorem sumPrefix_eval3093 (f:DFormula) (ρ:A.Env) (k:A.α) :
    feval E (push k ρ) (sumPrefixD3093 f) ↔ ∃a c,SumHist3093 A P f ρ k a c := by
  unfold sumPrefixD3093
  change (∃a c,feval E (push c (push a (push k ρ))) (sumBody3093 f))↔_
  simp only [sumBody3093_eval A P]
  rfl

theorem sum_exists3093 (f:DFormula) (ρ:A.Env)
    (total:∀i:A.α,∃v,feval E (push v (push i ρ)) f) (k:A.α):
    ∃a c,SumHist3093 A P f ρ k a c := by
  obtain ⟨a,c,hzero⟩:=(B).singleton A.zero
  have hb:feval E (push A.zero ρ) (sumPrefixD3093 f):=(sumPrefix_eval3093 A P f _ _).mpr
    ⟨a,c,hzero,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩
  have step (k:A.α) (hk:feval E (push k ρ) (sumPrefixD3093 f)):
      feval E (push (A.succ k) ρ) (sumPrefixD3093 f) := by
    obtain ⟨a,c,h0,hstep⟩:=(sumPrefix_eval3093 A P f _ _).mp hk
    obtain ⟨v,hv⟩:=total k
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k (A.add (beta E a c k) v)
    apply (sumPrefix_eval3093 A P f _ _).mpr
    refine ⟨r,s,(hprev _ (zero_le A C0 _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with h|rfl
    · obtain ⟨w,hw,he⟩:=hstep i h
      refine ⟨w,hw,?_⟩
      rw [hprev _ ((succ_le_lt A C0 _ _).mpr h),hprev _ (lt_le A _ _ h)]
      exact he
    · refine ⟨v,hv,?_⟩
      change beta E r s (A.succ i)=A.add (beta E a c i) v at hnew
      rw [hnew,hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
  exact (sumPrefix_eval3093 A P f _ _).mp (I (sumPrefixD3093 f) ρ hb step k)

theorem sum_unique3093 (f:DFormula) (ρ:A.Env) (k a c r s:A.α)
    (funct:∀ i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (ha:SumHist3093 A P f ρ k a c) (hr:SumHist3093 A P f ρ k r s) :
    beta E a c k=beta E r s k := by
  let σ:=compareEnv E k a c r s
  have hb:feval E (push A.zero σ) equalPrefixD:=(equalPrefixD_internal E H _).mpr (fun _=>ha.1.trans hr.1.symm)
  have step(i:A.α)(hi:feval E (push i σ) equalPrefixD):feval E (push (A.succ i) σ) equalPrefixD:=by
    apply (equalPrefixD_internal E H _).mpr
    intro hn
    have hlt:ltP A i k:=(succ_le_lt A C0 _ _).mp hn
    obtain ⟨v,hv,he⟩:=ha.2 i hlt
    obtain ⟨w,hw,hf⟩:=hr.2 i hlt
    have hvw:=funct i v w hv hw
    have heq:beta E a c i=beta E r s i:=(equalPrefixD_internal E H _).mp hi (lt_le A _ _ hlt)
    change beta E a c (A.succ i)=beta E r s (A.succ i)
    rw [he,hf,heq,hvw]
  exact (equalPrefixD_internal E H _).mp (I equalPrefixD σ hb step k) (ATG.PAResearch.L2525.le_refl A C0 _)

#print axioms sumBody3093_eval
#print axioms sum_exists3093
#print axioms sum_unique3093
end ATG.PAResearch.L3093
