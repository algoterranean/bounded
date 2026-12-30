import PABetaFinal2525
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- The child graph f has output slot 0, scan-index slot 1, outer parameters
-- thereafter. The scan is a deterministic numeric primitive recursion.
def BoolOutput (v:A.α):Prop := v=A.zero∨v=oneA A

noncomputable def orRun (a b:A.α):A.α := by
  classical exact if a=oneA A∨b=oneA A then oneA A else A.zero

def orD (a b o:PATerm):DFormula :=
  dor (dand (dor (.eq a (.succ .zero)) (.eq b (.succ .zero))) (.eq o (.succ .zero)))
      (dand (.neg (dor (.eq a (.succ .zero)) (.eq b (.succ .zero)))) (.eq o .zero))

include P in
theorem orD_eval (ρ:A.Env) (a b o:PATerm) :
    feval E ρ (orD a b o) ↔ Arithmetic.teval E ρ o=orRun A (Arithmetic.teval E ρ a) (Arithmetic.teval E ρ b) := by
  classical
  unfold orD orRun
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dor_eval]
  have hneg:feval E ρ (.neg (dor (.eq a (.succ .zero)) (.eq b (.succ .zero)))) ↔
      ¬feval E ρ (dor (.eq a (.succ .zero)) (.eq b (.succ .zero))) := Iff.rfl
  rw [hneg,Arithmetic.dor_eval]
  change (((Arithmetic.teval E ρ a=oneA A∨Arithmetic.teval E ρ b=oneA A)∧Arithmetic.teval E ρ o=oneA A)∨
    (¬(Arithmetic.teval E ρ a=oneA A∨Arithmetic.teval E ρ b=oneA A)∧Arithmetic.teval E ρ o=A.zero))↔_
  by_cases h:Arithmetic.teval E ρ a=oneA A∨Arithmetic.teval E ρ b=oneA A <;> simp [h]

-- Literal paid prefix for linear Boolean recursion.
-- Free k0, parameters from 1 onward. Introduce a,c; universal i<k
-- then existential child value v, previous accumulator p, next accumulator w.
def childMap : TS
  | 0=>.var 2
  | 1=>.var 3
  | j+2=>.var (j+7)

def scanBody (f:DFormula) : DFormula :=
  dand (dbeta (.var 1) (.var 0) .zero .zero)
    (dallBelow (.var 2) (.ex (.ex (.ex
      (dand (dand (substF childMap f)
        (dand (dbeta (.var 5) (.var 4) (.var 3) (.var 1))
              (dbeta (.var 5) (.var 4) (.succ (.var 3)) (.var 0))))
        (orD (.var 1) (.var 2) (.var 0)))))))

def scanPrefixD (f:DFormula):DFormula:=.ex (.ex (scanBody f))

def ScanHist (f:DFormula) (ρ:A.Env) (k a c:A.α):Prop :=
  beta E a c A.zero=A.zero ∧
  ∀i,ltP A i k→∃v,feval E (push v (push i ρ)) f ∧
    beta E a c (A.succ i)=orRun A (beta E a c i) v

theorem scanBody_eval (f:DFormula) (ρ:A.Env) (k a c:A.α) :
    feval E (push c (push a (push k ρ))) (scanBody f) ↔ ScanHist A P f ρ k a c := by
  unfold scanBody ScanHist
  rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨v,p,w,hh⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,orD_eval A P] at hh
    have hm:Arithmetic.envT E (push w (push p (push v (push i (push c (push a (push k ρ))))))) childMap=push v (push i ρ):=by
      funext j;rcases j with _|_|j <;> rfl
    rw [hm] at hh
    have hp:p=beta E a c i:=hh.1.2.1
    have hw:w=beta E a c (A.succ i):=hh.1.2.2
    have hstep:w=orRun A p v:=hh.2
    exact ⟨v,hh.1.1,hw.symm.trans (hstep.trans (congrArg (fun x=>orRun A x v) hp))⟩
  · rintro ⟨h0,h⟩
    refine ⟨h0.symm,?_⟩
    intro i hi
    obtain ⟨v,hv,hstep⟩:=h i hi
    refine ⟨v,beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,orD_eval A P]
    have hm:Arithmetic.envT E (push (beta E a c (A.succ i)) (push (beta E a c i) (push v (push i (push c (push a (push k ρ))))))) childMap=push v (push i ρ):=by
      funext j;rcases j with _|_|j <;> rfl
    rw [hm]
    exact ⟨⟨hv,⟨rfl,rfl⟩⟩,hstep⟩

theorem scanPrefix_eval (f:DFormula) (ρ:A.Env) (k:A.α) :
    feval E (push k ρ) (scanPrefixD f) ↔ ∃a c,ScanHist A P f ρ k a c := by
  unfold scanPrefixD
  change (∃a c,feval E (push c (push a (push k ρ))) (scanBody f))↔_
  simp only [scanBody_eval A P]
  rfl

theorem scan_exists (f:DFormula) (ρ:A.Env)
    (total:∀i:A.α,∃v,feval E (push v (push i ρ)) f) (k:A.α):
    ∃a c,ScanHist A P f ρ k a c := by
  obtain ⟨a,c,hzero⟩:=(B).singleton A.zero
  have hb:feval E (push A.zero ρ) (scanPrefixD f):=(scanPrefix_eval A P f _ _).mpr
    ⟨a,c,hzero,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩
  have step (k:A.α) (hk:feval E (push k ρ) (scanPrefixD f)):
      feval E (push (A.succ k) ρ) (scanPrefixD f) := by
    obtain ⟨a,c,h0,hstep⟩:=(scanPrefix_eval A P f _ _).mp hk
    obtain ⟨v,hv⟩:=total k
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k (orRun A (beta E a c k) v)
    apply (scanPrefix_eval A P f _ _).mpr
    refine ⟨r,s,(hprev _ (zero_le A C0 _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with h|rfl
    · obtain ⟨w,hw,he⟩:=hstep i h
      refine ⟨w,hw,?_⟩
      rw [hprev _ ((succ_le_lt A C0 _ _).mpr h),hprev _ (lt_le A _ _ h)]
      exact he
    · refine ⟨v,hv,?_⟩
      change beta E r s (A.succ i)=orRun A (beta E a c i) v at hnew
      rw [hnew,hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
  exact (scanPrefix_eval A P f _ _).mp (I (scanPrefixD f) ρ hb step k)

theorem scan_unique (f:DFormula) (ρ:A.Env) (k a c r s:A.α)
    (funct:∀ i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (ha:ScanHist A P f ρ k a c) (hr:ScanHist A P f ρ k r s) :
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

#print axioms scanBody_eval
#print axioms scan_exists
#print axioms scan_unique
end ATG.PAResearch.L2573
