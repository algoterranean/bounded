import NativeWindowPA2925
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open Arithmetic (feval beta push)
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

-- Replayed equivalent definitions/lemmas from archived L2557/L2565
-- because those old proof objects are not in the cold checkpoint.
noncomputable def powRun (b d:A.α):A.α:=
  Classical.choose (pow_graph_total_unique A P b d)
theorem powRun_graph (b d y:A.α):PowGraph A P b d y↔y=powRun A P b d:=by
  have h:=Classical.choose_spec (pow_graph_total_unique A P b d)
  exact ⟨h.2 y,fun he=>he.symm ▸ h.1⟩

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


end ATG.PAResearch.L3321
