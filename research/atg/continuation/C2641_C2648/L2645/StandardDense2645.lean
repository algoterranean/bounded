import Narrow2645

-- EXACT DECLARATIONS FROM C2585_C2592/L2589/StandardEscape2589.lean
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval push)
def StandardNat : Arithmetic.{0} where
  α:=Nat
  zero:=0
  succ:=Nat.succ
  add:=Nat.add
  mul:=Nat.mul
  le:=Nat.le
  lt:=Nat.lt
  rem:=Nat.mod

theorem StandardNat_PA : ModelsPA StandardNat := by
  constructor
  · intro p hp ρ
    simp [PeanoAxioms] at hp
    rcases hp with h|h|h|h|h|h
    · subst p; exact fun x=>Nat.succ_ne_zero x
    · subst p; exact fun x y h=>Nat.succ.inj h
    · subst p; exact fun x=>Nat.add_zero x
    · subst p; exact fun x y=>Nat.add_succ x y
    · subst p; exact fun x=>Nat.mul_zero x
    · subst p; exact fun x y=>Nat.mul_succ x y
  · intro f ρ hb hs n
    induction n with
    | zero=>exact hb
    | succ n ih=>exact hs n ih

theorem standard_term_eval (t:PATerm) (ρ:Nat→Nat):
    Arithmetic.teval StandardNat ρ t=t.evalE ρ := by
  induction t <;> simp_all [Arithmetic.teval,StandardNat,PATerm.evalE]

theorem standard_formula_eval (f:DFormula) (ρ:Nat→Nat):
    feval StandardNat ρ f ↔ f.evalE ρ := by
  have hp (x:Nat) (η:Nat→Nat):Arithmetic.push (A:=StandardNat) x η=pushE x η := by
    funext i;cases i <;> rfl
  induction f generalizing ρ with
  | eq s t=>
    change (Arithmetic.teval StandardNat ρ s=Arithmetic.teval StandardNat ρ t)↔_
    rw [standard_term_eval,standard_term_eval]
    rfl
  | neg f ih=>
    change (¬feval StandardNat ρ f)↔_
    exact not_congr (ih ρ)
  | imp f g ih jh=>
    change (feval StandardNat ρ f→feval StandardNat ρ g)↔_
    exact imp_congr (ih ρ) (jh ρ)
  | all f ih=>
    change (∀x:Nat,feval StandardNat (push x ρ) f)↔_
    exact forall_congr' (fun x=>by simpa only [hp] using ih (push (A:=StandardNat) x ρ))
  | ex f ih=>
    change (∃x:Nat,feval StandardNat (push x ρ) f)↔_
    exact exists_congr (fun x=>by simpa only [hp] using ih (push (A:=StandardNat) x ρ))


end ATG.PAResearch.L2589

-- EXACT DECLARATIONS FROM C2577_C2584/L2581/NumericLength2581.lean
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541
open Arithmetic (beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
theorem power_zero_graph (b y:A.α) (h:PowGraph A P b A.zero y): y=oneA A := by
  obtain ⟨a,c,hs,hy⟩:=h
  exact hy.symm.trans hs.1

theorem power_next_graph (b k y:A.α) (h:PowGraph A P b (A.succ k) y):
    ∃u,PowGraph A P b k u∧y=A.mul b u := by
  obtain ⟨a,c,hseq,hy⟩:=h
  refine ⟨beta E a c k,⟨a,c,⟨hseq.1,?_⟩,rfl⟩,?_⟩
  · intro i hi;exact hseq.2 i ((lt_succ_cases A C0 _ _).mpr (Or.inl hi))
  · exact hy.symm.trans (hseq.2 k (lt_self_succ A C0 _))


end ATG.PAResearch.L2581

-- EXACT DECLARATIONS FROM C2633_C2640/L2637/DenseBarrier2637.lean
namespace ATG.PAResearch.L2637
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2581 ATG.PAResearch.L2589
theorem power_standard (b k y:Nat):PowGraph StandardNat StandardNat_PA b k y↔y=b^k := by
  induction k generalizing y with
  | zero=>
    constructor
    · intro h;exact power_zero_graph StandardNat StandardNat_PA _ _ h
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique StandardNat StandardNat_PA b (0:Nat)
      have hu':u=(1:Nat):=power_zero_graph StandardNat StandardNat_PA _ _ hu
      rw [hu'] at hu
      rw [h];exact hu
  | succ k ih=>
    constructor
    · intro h
      obtain ⟨u,hu,hy⟩:=power_next_graph StandardNat StandardNat_PA b k y h
      rw [hy,(ih u).mp hu]
      change b*b^k=b^(k+1)
      rw [Nat.pow_succ,Nat.mul_comm]
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique StandardNat StandardNat_PA b (k+1)
      obtain ⟨v,hv,heu⟩:=power_next_graph StandardNat StandardNat_PA b k u hu
      rw [(ih v).mp hv] at heu
      have he:u=y:=by
        change u=b*b^k at heu
        rw [heu,h,Nat.pow_succ,Nat.mul_comm]
      exact he▸hu


end ATG.PAResearch.L2637

-- EXACT SOURCE C2617_C2624/L2621/LiteralBounded2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517
set_option maxHeartbeats 1000000

-- Pure bounded syntax without any substitution constructor. The order
-- predicates are the conventional arithmetic order definitions.
inductive LiteralBounded : DFormula→Type
  | eq (s t:PATerm):LiteralBounded (.eq s t)
  | lt (s t:PATerm):LiteralBounded (dlt s t)
  | le (s t:PATerm):LiteralBounded (dle s t)
  | neg {p}:LiteralBounded p→LiteralBounded (.neg p)
  | imp {p q}:LiteralBounded p→LiteralBounded q→LiteralBounded (.imp p q)
  | and {p q}:LiteralBounded p→LiteralBounded q→LiteralBounded (dand p q)
  | or {p q}:LiteralBounded p→LiteralBounded q→LiteralBounded (dor p q)
  | all (t:PATerm) {p}:LiteralBounded p→LiteralBounded (dallBelow t p)
  | ex (t:PATerm) {p}:LiteralBounded p→LiteralBounded (dexBelow t p)

theorem subst_lift (s:TS) (t:PATerm):
    substT (under s) (liftT t)=liftT (substT s t):=by
  induction t <;> simp_all [substT,under,liftT]

theorem subst_le (s:TS) (t u:PATerm):
    substF s (dle t u)=dle (substT s t) (substT s u):=by
  simp [dle,substF,substT,under,subst_lift]

theorem subst_lt (s:TS) (t u:PATerm):
    substF s (dlt t u)=dlt (substT s t) (substT s u):=by
  simp [dlt,substF,substT,under,subst_lift]

theorem subst_dex (s:TS) (t:PATerm) (f:DFormula):
    substF s (dexBelow t f)=dexBelow (substT s t) (substF (under s) f):=by
  unfold dexBelow dand
  simp only [substF,subst_lt,substT,under,subst_lift]

theorem subst_dall (s:TS) (t:PATerm) (f:DFormula):
    substF s (dallBelow t f)=dallBelow (substT s t) (substF (under s) f):=by
  unfold dallBelow
  rw [substF,subst_dex,substF]

noncomputable def substLiteral (s:TS) {f:DFormula} (h:LiteralBounded f):LiteralBounded (substF s f):=by
  induction h generalizing s with
  | eq a b=>exact .eq _ _
  | le a b=>rw [subst_le];exact .le _ _
  | lt a b=>rw [subst_lt];exact .lt _ _
  | neg h ih=>exact .neg (ih s)
  | imp h k ih jh=>exact .imp (ih s) (jh s)
  | and h k ih jh=>exact .and (ih s) (jh s)
  | or h k ih jh=>exact .or (ih s) (jh s)
  | all t h ih=>rw [subst_dall];exact .all _ (ih _)
  | ex t h ih=>rw [subst_dex];exact .ex _ (ih _)

noncomputable def normalizeBounded {f:DFormula} (h:Bounded f):LiteralBounded f:=
  match h with
  | .eq a b=>.eq a b
  | .le a b=>.le a b
  | .lt a b=>.lt a b
  | .neg h=>.neg (normalizeBounded h)
  | .imp h k=>.imp (normalizeBounded h) (normalizeBounded k)
  | .and h k=>.and (normalizeBounded h) (normalizeBounded k)
  | .or h k=>.or (normalizeBounded h) (normalizeBounded k)
  | .all t h=>.all t (normalizeBounded h)
  | .ex t h=>.ex t (normalizeBounded h)
  | .subst s h=>substLiteral s (normalizeBounded h)

#print axioms subst_lift
#print axioms substLiteral
#print axioms normalizeBounded
end ATG.PAResearch.L2621

namespace ATG.PAResearch.L2645
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core ATG.PAResearch.L2637
open Arithmetic (feval teval)

theorem numeral_standard (ρ:Nat→Nat) (n:Nat):teval StandardNat ρ (numeral n)=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih

theorem denseGraph_standard (a b B K:Nat):
    feval StandardNat (graphEnv StandardNat B K) (denseGraph a b) ↔ B=2^(2^(a*K+b)+1) := by
  rw [denseGraph_eval StandardNat StandardNat_PA]
  simp only [numeral_standard,power_standard]
  change (∃n:Nat,n=2^(a*K+b)∧B=2^(n+1))↔_
  constructor
  · rintro ⟨n,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

-- Actual literal bounded witness matrix, with substitutions normalized away.
noncomputable def denseGraphLiteral (a b:Nat):LiteralBounded (denseGraphSigma a b).matrix :=
  normalizeBounded (denseGraphSigma a b).bounded

theorem denseGraph_literal_exact (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ (denseGraph a b)↔∃w,feval A (Arithmetic.push w ρ) (denseGraphSigma a b).matrix :=
  (denseGraphSigma a b).exact A P ρ

#print axioms ATG.PAResearch.L2589.StandardNat_PA
#print axioms ATG.PAResearch.L2637.power_standard
#print axioms denseGraph_standard
#print axioms denseGraphLiteral
#print axioms denseGraph_literal_exact
end ATG.PAResearch.L2645
