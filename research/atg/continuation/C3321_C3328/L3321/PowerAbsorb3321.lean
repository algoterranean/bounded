import PowerBase3321
import NativeWindowPA2925
import Unclocked2933
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2781
open Arithmetic (feval push)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "pw" => powRun A P

-- Actual powers represented by beta graphs, literal induction on the
-- internal second exponent, not recursion over external Nat.
def powComposeD3321:DFormula:=
  .ex (.ex (.ex (dand (dand (dand
    (powAt (.var 5) (.var 4) (.var 2))
    (powAt (.var 2) (.var 3) (.var 1)))
    (powAt (.var 5) (.mul (.var 4) (.var 3)) (.var 0)))
    (.eq (.var 0) (.var 1)))))
def composeEnv3321 (A:Arithmetic.{0})(a b:A.α):A.Env:=push a (fun _=>b)
theorem powComposeModel3321(d a b:A.α):
    feval A (push d (composeEnv3321 A a b)) powComposeD3321↔
      pw b (A.mul a d)=pw (pw b a) d:=by
  unfold powComposeD3321
  change (∃r s t,feval A (push t (push s (push r (push d (composeEnv3321 A a b))))) (dand _ _))↔_
  constructor
  · rintro ⟨r,s,t,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P,powAt_eval A P,powRun_graph A P,powRun_graph A P,powRun_graph A P] at h
    have hr:r=pw b a:=h.1.1.1
    have hs:s=pw r d:=h.1.1.2
    have ht:t=pw b (A.mul a d):=h.1.2
    have he:t=s:=h.2
    rw [←ht,he,hs,hr]
  · intro h
    refine ⟨pw b a,pw (pw b a) d,pw b (A.mul a d),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P,powAt_eval A P,powRun_graph A P,powRun_graph A P,powRun_graph A P]
    exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,h⟩

theorem powerCompose3321(a d b:A.α):pw b (A.mul a d)=pw (pw b a) d:=by
  let ρ:=composeEnv3321 A a b
  have hb:feval A (push A.zero ρ) powComposeD3321:=by
    apply (powComposeModel3321 A P _ _ _).mpr
    rw [(C).mul0,power_zero,power_zero]
  have hs(k:A.α)(hk:feval A (push k ρ) powComposeD3321):
      feval A (push (A.succ k) ρ) powComposeD3321:=by
    apply (powComposeModel3321 A P _ _ _).mpr
    rw [(C).mulS,power_add,power_succ,(powComposeModel3321 A P _ _ _).mp hk,mul_comm A C]
  exact (powComposeModel3321 A P _ _ _).mp ((C).induction powComposeD3321 ρ hb hs d)

def powBaseD3321:DFormula:=
  .ex (.ex (dand (dand
    (powAt (.var 3) (.var 2) (.var 1))
    (powAt (.var 4) (.var 2) (.var 0)))
    (dle (.var 1) (.var 0))))
def baseEnv3321(A:Arithmetic.{0})(b c:A.α):A.Env:=push b (fun _=>c)
theorem powBaseModel3321(d b c:A.α):
    feval A (push d (baseEnv3321 A b c)) powBaseD3321↔leP A (pw b d) (pw c d):=by
  unfold powBaseD3321
  change (∃r s,feval A (push s (push r (push d (baseEnv3321 A b c)))) (dand _ _))↔_
  have hle(r s:A.α):feval A (push s (push r (push d (baseEnv3321 A b c)))) (dle (.var 1) (.var 0))↔leP A r s:=by
    rw [←feval_expanded A C,Arithmetic.dle_eval _ (expanded_base A C)]
    rfl
  constructor
  · rintro ⟨r,s,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P,powRun_graph A P,powRun_graph A P,hle] at h
    have hr:r=pw b d:=h.1.1
    have hs:s=pw c d:=h.1.2
    rw [←hr,←hs]
    exact h.2
  · intro h
    refine ⟨pw b d,pw c d,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P,powRun_graph A P,powRun_graph A P,hle]
    exact ⟨⟨rfl,rfl⟩,h⟩

theorem powerBaseMono3321(b c d:A.α)(hbc:leP A b c):leP A (pw b d) (pw c d):=by
  let ρ:=baseEnv3321 A b c
  have hb:feval A (push A.zero ρ) powBaseD3321:=by
    apply (powBaseModel3321 A P _ _ _).mpr
    rw [power_zero,power_zero]
    exact le_refl A C _
  have hs(k:A.α)(hk:feval A (push k ρ) powBaseD3321):
      feval A (push (A.succ k) ρ) powBaseD3321:=by
    apply (powBaseModel3321 A P _ _ _).mpr
    rw [power_succ,power_succ]
    have hprev:leP A (pw b k) (pw c k):=(powBaseModel3321 A P _ _ _).mp hk
    have h1:=mul_mono_left A C _ _ b hprev
    have h2:=mul_mono_left A C _ _ (pw c k) hbc
    rw [mul_comm A C (pw c k) b,mul_comm A C (pw c k) c] at h2
    exact le_trans A C _ _ _ h1 h2
  exact (powBaseModel3321 A P _ _ _).mp ((C).induction powBaseD3321 ρ hb hs d)

theorem powerExpMono3321(b d D:A.α)(hb:leP A (oneA A) b)(hd:leP A d D):
    leP A (pw b d) (pw b D):=
  powerGraphMono2925 A P b d D _ _ hb hd ((powRun_graph A P _ _ _).mpr rfl) ((powRun_graph A P _ _ _).mpr rfl)

-- Internal e is the literal numeric program code, d its internal degree.
-- a bounds prefix-query base by (n+2)^a. No standard bound on e or d.
def stageDegree3321(e a d:A.α):A.α:=A.succ (A.add (A.mul a d) e)
theorem stageAbsorb3321(n e a d:A.α):
    let B:=A.add n (twoA A)
    let h:=stageDegree3321 A e a d
    let s:=pw B h
    ltP A e s ∧ leP A B s ∧
      ∀x,leP A x (pw B a)→leP A (pw x d) s:=by
  dsimp only
  let B:=A.add n (twoA A)
  let h:=stageDegree3321 A e a d
  have hB:leP A (twoA A) B:=add_ge_right A C _ _
  have hB1:leP A (oneA A) B:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hB
  have hE:leP A e h:=le_trans A C _ _ _ (add_ge_right A C _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hAD:leP A (A.mul a d) h:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have h1:leP A (oneA A) h:=(succ_le_lt A C _ _).mpr (succ_pos A C _)
  have he:leP A (A.succ e) (pw B h):=le_trans A C _ _ _
    (powerGraphLower2933 A P B e _ hB ((powRun_graph A P _ _ _).mpr rfl))
    (powerExpMono3321 A P B e h hB1 hE)
  refine ⟨(succ_le_lt A C _ _).mp he,?_,?_⟩
  · have hh:=powerExpMono3321 A P B (oneA A) h hB1 h1
    rw [power_one] at hh
    exact hh
  · intro x hx
    have hm:=powerBaseMono3321 A P x (pw B a) d hx
    rw [←powerCompose3321 A P a d B] at hm
    exact le_trans A C _ _ _ hm (powerExpMono3321 A P B (A.mul a d) h hB1 hAD)
#print axioms powComposeModel3321
#print axioms powerCompose3321
#print axioms powBaseModel3321
#print axioms powerBaseMono3321
#print axioms powerExpMono3321
#print axioms stageAbsorb3321
end ATG.PAResearch.L3321
