import SigmaBase2621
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
