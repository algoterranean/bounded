import PADivision2525
import LengthUnique2517
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

-- Definitional expansion of the bare Peano carrier. The original
-- auxiliary le/lt/rem fields are ignored; order and remainder derived.
noncomputable def expanded (C:Core A) : Arithmetic where
  α:=A.α
  zero:=A.zero
  succ:=A.succ
  add:=A.add
  mul:=A.mul
  le:=leP A
  lt:=ltP A
  rem:=intendedRem A C

theorem teval_expanded (C:Core A) (ρ:A.Env) (t:PATerm) :
    teval (expanded A C) ρ t=teval A ρ t := by
  induction t <;> simp_all [Arithmetic.teval,expanded]

theorem feval_expanded (C:Core A) (ρ:A.Env) (p:DFormula) :
    feval (expanded A C) ρ p↔feval A ρ p := by
  induction p generalizing ρ with
  | eq s t=>simp [Arithmetic.feval,teval_expanded]
  | neg p ih=>simp [Arithmetic.feval,ih]
  | imp p q ih jh=>simp [Arithmetic.feval,ih,jh]
  | all p ih=>simp only [Arithmetic.feval]; exact forall_congr' (fun x=>ih (push x ρ))
  | ex p ih=>simp only [Arithmetic.feval]; exact exists_congr (fun x=>ih (push x ρ))

theorem expanded_induction (C:Core A) : (expanded A C).Induction := by
  intro f ρ hb hs x
  apply (feval_expanded A C (push x ρ) f).mpr
  have h0:feval A (push A.zero ρ) f :=
    (feval_expanded A C (push A.zero ρ) f).mp hb
  have step (y:A.α) (hy:feval A (push y ρ) f):feval A (push (A.succ y) ρ) f :=
    (feval_expanded A C (push (A.succ y) ρ) f).mp (hs y ((feval_expanded A C (push y ρ) f).mpr hy))
  exact C.induction f ρ h0 step x

theorem expanded_base (C:Core A) : (expanded A C).Base where
  zeroNeOne:=fun h=>C.noZero _ h.symm
  zeroLe:=zero_le A C
  reflLe:=le_refl A C
  notLtZero:=not_lt_zero A C
  ltSucc:=lt_succ_cases A C
  ltLe:=lt_le A
  succLe:=succ_le_lt A C
  leSucc:=le_succ_cases A C
  leDiff:=fun _ _=>Iff.rfl
  ltDiff:=fun _ _=>Iff.rfl
  succPos:=succ_pos A C
  remainder:=remainder_unique A C

noncomputable def expanded_half (C:Core A) : Half (expanded A C) where
  half:=fun x=>intendedDiv A C x (twoA A)
  graph:=fun x y=>quotient_range A C x (twoA A) y (succ_pos A C _)

theorem two_mul (C:Core A) (x:A.α) :
    A.mul (twoA A) x=A.add x x := by
  change A.mul (A.succ (A.succ A.zero)) x=A.add x x
  rw [succ_mul A C,succ_mul A C,zero_mul A C,zero_add A C]

theorem half_zero (C:Core A) :
    (expanded_half A C).half A.zero=A.zero := by
  have hg:=intended_div_graph A C A.zero (twoA A) (succ_pos A C _)
  have h0:DivRel A A.zero (twoA A) A.zero A.zero := by
    exact ⟨by rw [C.mul0,C.add0],succ_pos A C _⟩
  exact (div_unique A C _ _ _ _ _ _ hg h0).1

theorem half_one (C:Core A) :
    (expanded_half A C).half (oneA A)=A.zero := by
  have hg:=intended_div_graph A C (oneA A) (twoA A) (succ_pos A C _)
  have h0:DivRel A (oneA A) (twoA A) A.zero (oneA A) := by
    exact ⟨by rw [C.mul0,zero_add A C],lt_self_succ A C _⟩
  exact (div_unique A C _ _ _ _ _ _ hg h0).1

theorem half_positive_except_one (C:Core A) (x:A.α)
    (hp:ltP A A.zero x) (hne:x≠oneA A) :
    ltP A A.zero ((expanded_half A C).half x) := by
  rcases zero_or_pos A C ((expanded_half A C).half x) with h0|h
  · have hb:=div_bound A C x (twoA A) _ _ (intended_div_graph A C x (twoA A) (succ_pos A C _))
    change intendedDiv A C x (twoA A)=A.zero at h0
    rw [h0,mul_one A C] at hb
    have hx:ltP A x (twoA A):=hb.2
    rcases (lt_succ_cases A C x (oneA A)).mp hx with hlt|he
    · exact False.elim (lt_not_le A C _ _ hp ((lt_succ_le A C _ _).mp hlt))
    · exact False.elim (hne he)
  · exact h

theorem one_le_of_pos (C:Core A) (x:A.α) (hp:ltP A A.zero x) :
    leP A (oneA A) x :=(succ_le_lt A C _ _).mpr hp

theorem add_one (C:Core A) (x:A.α) : A.add x (oneA A)=A.succ x := by
  change A.add x (A.succ A.zero)=A.succ x
  rw [C.addS,C.add0]

theorem half_succ_le (C:Core A) (x:A.α) (hp:ltP A A.zero x) :
    leP A (A.succ ((expanded_half A C).half x)) x := by
  let q:=intendedDiv A C x (twoA A)
  change leP A (A.succ q) x
  rcases zero_or_pos A C q with hz|hq
  · rw [hz]; exact one_le_of_pos A C x hp
  · have hle:=one_le_of_pos A C q hq
    have ha:=add_mono_left A C (oneA A) q q hle
    rw [add_one A C,←two_mul A C] at ha
    have hb:leP A (A.mul (twoA A) q) x :=
      (div_bound A C x (twoA A) q _ (intended_div_graph A C x (twoA A) (succ_pos A C _))).1
    exact le_trans A C _ _ _ ha hb

theorem half_step_budget (C:Core A) (i q:A.α) (hp:ltP A A.zero q) :
    leP A (A.add (A.succ i) ((expanded_half A C).half q)) (A.add i q) := by
  have h:=add_mono_left A C _ _ i (half_succ_le A C q hp)
  rw [C.addS] at h
  rw [succ_add A C]
  exact h

theorem add_le_self (C:Core A) (z q:A.α) (h:leP A (A.add z q) z) : q=A.zero := by
  rcases zero_or_pos A C q with hz|hp
  · exact hz
  · obtain ⟨d,hd⟩:=h
    rw [add_assoc A C] at hd
    have he:A.add q d=A.zero:=add_cancel_left A C _ _ z (hd.trans (C.add0 _).symm)
    have hle:leP A q A.zero:=⟨d,he⟩
    exact False.elim (lt_not_le A C _ _ hp hle)

theorem expanded_length_laws (C:Core A) : LengthLaws (expanded A C) (expanded_half A C) where
  zeroOrPos:=zero_or_pos A C
  posNeZero:=pos_ne_zero A C
  zeroAdd:=zero_add A C
  leTrans:=fun h1 h2=>le_trans A C _ _ _ h1 h2
  ltLeTrans:=fun h1 h2=>lt_le_trans A C _ _ _ h1 h2
  ltTrans:=fun h1 h2=>lt_trans A C _ _ _ h1 h2
  trichotomy:=trichotomy A C
  addLeSelf:=add_le_self A C
  halfZero:=half_zero A C
  halfOne:=half_one A C
  halfPositiveExceptOne:=half_positive_except_one A C
  stepBudget:=half_step_budget A C

#print axioms feval_expanded
#print axioms expanded_induction
#print axioms expanded_base
#print axioms expanded_half
#print axioms expanded_length_laws
end ATG.PAResearch.L2525
