import PNP.Intuitionistic.Realizability

/-! The computational induction step of the ordinary realizability argument.
The predicate B is an external parameter, while the witness constructor is an
actual closed program. This proves the NP-PIND witness transformation, not a
global arithmetic soundness theorem. `ArithmeticInduction` connects this
program to a uniform realizer for actual NP-PIND normal-form formulas.
-/
namespace PNP.Intuitionistic

def boundedWitness (b : Nat) (F : Nat → Nat → Nat) (t : Nat → Nat) : Nat → Nat :=
  limitedRec (min b (t 0)) (fun x y => min (F x y) (t x)) (fun x => 2 * t x + 1)

@[simp] theorem boundedWitness_zero (b F t) : boundedWitness b F t 0 = min b (t 0) := by
  exact limitedRec_zero _ _ _

theorem boundedWitness_pos (b F t n) (h : n ≠ 0) :
    boundedWitness b F t n = min (F n (boundedWitness b F t (n / 2))) (t n) := by
  unfold boundedWitness
  rw [limitedRec_pos _ _ _ _ h]
  apply lengthClip_eq
  have := Nat.min_le_right (F n (limitedRec (min b (t 0))
    (fun x y => min (F x y) (t x)) (fun x => 2 * t x + 1) (n / 2))) (t n)
  omega

/-- External induction justifies the candidate program whenever the premise
realizers supply a valid base and a valid predecessor-to-successor transformer. -/
theorem boundedWitness_correct (t : Nat → Nat) (B : Nat → Nat → Prop)
    (b : Nat) (F : Nat → Nat → Nat)
    (base : b ≤ t 0 ∧ B 0 b)
    (step : ∀ x y, y ≤ t (x / 2) ∧ B (x / 2) y →
      F x y ≤ t x ∧ B x (F x y)) :
    ∀ x, boundedWitness b F t x ≤ t x ∧ B x (boundedWitness b F t x) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      by_cases hx : x = 0
      · subst x
        simpa only [boundedWitness_zero, Nat.min_eq_left base.1] using base
      · have prev := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide))
        have next := step x _ prev
        simpa only [boundedWitness_pos b F t x hx, Nat.min_eq_left next.1] using next

private def addT (s t : Term Γ .nat) : Term Γ .nat := .app (.app (.prim .add) s) t
private def mulT (s t : Term Γ .nat) : Term Γ .nat := .app (.app (.prim .mul) s) t
private def minT (s t : Term Γ .nat) : Term Γ .nat := .app (.app (.prim .min) s) t

/-- One closed higher-type program implements the induction witness operation.
Its arguments are bound t, base b, and step F, in that order. -/
def inductionProgram : Term []
    (.arr (.arr .nat .nat) (.arr .nat
      (.arr (.arr .nat (.arr .nat .nat)) (.arr .nat .nat)))) :=
  .lam (.lam (.lam (
    .app (.app (.app (.prim .lrec)
      (minT (.var (.there .here)) (.app (.var (.there (.there .here))) (.num 0))))
      (.lam (.lam (minT
        (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
        (.app (.var (.there (.there (.there (.there .here))))) (.var (.there .here)))))))
      (.lam (addT (mulT (.num 2)
        (.app (.var (.there (.there (.there .here)))) (.var .here))) (.num 1))))))

theorem inductionProgram_eval :
    inductionProgram.eval Env.nil = fun t b F => boundedWitness b F t := by
  rfl

/-- Feasibility of the witness is obtained by closed-term construction,
not supplied as a hypothesis about this witness function. -/
theorem boundedWitness_inH (t : H (.arr .nat .nat)) (b : Nat)
    (F : H (.arr .nat (.arr .nat .nat))) :
    InH (a := .arr .nat .nat) (boundedWitness b F.val t.val) := by
  exact (((H.ofTerm inductionProgram).app t).app (H.num b)).app F |>.property

end PNP.Intuitionistic
