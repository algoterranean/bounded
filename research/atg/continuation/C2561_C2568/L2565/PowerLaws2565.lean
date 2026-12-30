import ActualBinary2557
namespace ATG.PAResearch.L2565
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2557
open Arithmetic (feval beta push)
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "I" => expanded_induction A C0

theorem power_zero (b:A.α) : powRun A P b A.zero=oneA A := by
  obtain ⟨a,c,h,he⟩:=(powRun_graph A P b A.zero _).mpr rfl
  exact he.symm.trans h.1

theorem power_succ (b d:A.α) : powRun A P b (A.succ d)=A.mul b (powRun A P b d) := by
  obtain ⟨a,c,h,he⟩:=(powRun_graph A P b (A.succ d) _).mpr rfl
  have hprefix:PowSeq A P b d a c:=
    ⟨h.1,fun i hi=>h.2 i ((lt_succ_cases A C0 _ _).mpr (Or.inl hi))⟩
  have hpre:beta E a c d=powRun A P b d:=
    (powRun_graph A P b d _).mp ⟨a,c,hprefix,rfl⟩
  rw [he.symm,h.2 d (lt_self_succ A C0 _),hpre]

-- Literal pure formula for power addition with free t,a,b.
def powAddD : DFormula :=
  .ex (.ex (.ex (dand (dand (dand
    (powAt (.var 5) (.var 4) (.var 2))
    (powAt (.var 5) (.var 3) (.var 1)))
    (powAt (.var 5) (.add (.var 4) (.var 3)) (.var 0)))
    (.eq (.var 0) (.mul (.var 2) (.var 1))))))

def powAddEnv (a b:A.α):A.Env
  | 0=>a
  | _=>b

theorem powAddD_eval (t a b:A.α) :
    feval A (push t (powAddEnv A a b)) powAddD ↔
      powRun A P b (A.add a t)=A.mul (powRun A P b a) (powRun A P b t) := by
  unfold powAddD
  change (∃r s u,feval A (push u (push s (push r (push t (powAddEnv A a b))))) (dand _ _))↔_
  constructor
  · rintro ⟨r,s,u,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      powAt_eval A P,powAt_eval A P,powAt_eval A P,powRun_graph A P,powRun_graph A P,powRun_graph A P] at h
    have hr:r=powRun A P b a:=h.1.1.1
    have hs:s=powRun A P b t:=h.1.1.2
    have hu:u=powRun A P b (A.add a t):=h.1.2
    have he:u=A.mul r s:=h.2
    rw [←hu,he,hr,hs]
  · intro h
    refine ⟨powRun A P b a,powRun A P b t,powRun A P b (A.add a t),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      powAt_eval A P,powAt_eval A P,powAt_eval A P,powRun_graph A P,powRun_graph A P,powRun_graph A P]
    exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,h⟩

theorem power_add (a t b:A.α) :
    powRun A P b (A.add a t)=A.mul (powRun A P b a) (powRun A P b t) := by
  let ρ:=powAddEnv A a b
  have hb:feval A (push A.zero ρ) powAddD:=by
    apply (powAddD_eval A P _ _ _).mpr
    rw [(C0).add0,power_zero]
    exact (mul_one A C0 _).symm
  have hs (k:A.α) (hk:feval A (push k ρ) powAddD):
      feval A (push (A.succ k) ρ) powAddD := by
    apply (powAddD_eval A P _ _ _).mpr
    rw [(C0).addS,power_succ,power_succ,(powAddD_eval A P _ _ _).mp hk]
    rw [←mul_assoc A C0,mul_comm A C0 b (powRun A P b a),mul_assoc A C0]
  exact (powAddD_eval A P _ _ _).mp ((C0).induction powAddD ρ hb hs t)

theorem power_one (b:A.α) : powRun A P b (oneA A)=b := by
  change powRun A P b (A.succ A.zero)=b
  rw [power_succ,power_zero]
  exact mul_one A C0 _

theorem msp_zero (x:A.α) : mspRun A P x A.zero=x :=
  ((mspRun_graph A P x A.zero x).mp ((div_at_zero A P _ _).mpr rfl)).symm

theorem msp_next (x i:A.α) : mspRun A P x (A.succ i)=(Q).half (mspRun A P x i) := by
  symm
  apply (mspRun_graph A P _ _ _).mp
  exact (div_at_succ A P _ _ _).mpr ⟨mspRun A P x i,(mspRun_graph A P _ _ _).mpr rfl,rfl⟩

theorem msp_one (x:A.α) : mspRun A P x (oneA A)=(Q).half x := by
  change mspRun A P x (A.succ A.zero)=_
  rw [msp_next,msp_zero]

theorem msp_parity (x i:A.α) :
    mspRun A P x i=A.mul (twoA A) (mspRun A P x (A.succ i)) ∨
    mspRun A P x i=A.succ (A.mul (twoA A) (mspRun A P x (A.succ i))) := by
  rw [msp_next]
  let z:=mspRun A P x i
  have h:= (intended_div_graph A C0 z (twoA A) (succ_pos A C0 _)).1
  change z=A.add (A.mul (twoA A) ((Q).half z)) ((E).rem z (twoA A)) at h
  rcases rem_bool A P z with hz|ho
  · rw [hz,(C0).add0] at h
    exact Or.inl h
  · rw [ho,add_one A C0] at h
    exact Or.inr h

#print axioms power_add
#print axioms msp_next
#print axioms msp_parity
end ATG.PAResearch.L2565
