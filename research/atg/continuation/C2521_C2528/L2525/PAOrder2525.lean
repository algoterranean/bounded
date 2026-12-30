import PAAlgebra2525
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval teval push)
variable (A : Arithmetic)

def leP (x y:A.α) : Prop := ∃ d,A.add x d=y
def ltP (x y:A.α) : Prop := ∃ d,A.add x (A.succ d)=y

theorem dle_eval_pure (ρ : A.Env) (s t:PATerm) :
    feval A ρ (dle s t)↔leP A (teval A ρ s) (teval A ρ t) := by
  change (∃ d,A.add (teval A (push d ρ) (liftT s)) d=teval A (push d ρ) (liftT t))↔_
  simp only [Arithmetic.liftT_eval]
  rfl

theorem dlt_eval_pure (ρ : A.Env) (s t:PATerm) :
    feval A ρ (dlt s t)↔ltP A (teval A ρ s) (teval A ρ t) := by
  change (∃ d,A.add (teval A (push d ρ) (liftT s)) (A.succ d)=teval A (push d ρ) (liftT t))↔_
  simp only [Arithmetic.liftT_eval]
  rfl

def predD : DFormula :=
  dor (.eq (.var 0) .zero) (.ex (.eq (.var 1) (.succ (.var 0))))

theorem predD_exact (ρ:A.Env) :
    feval A ρ predD↔(ρ 0=A.zero∨∃ x,ρ 0=A.succ x) := by
  unfold predD
  rw [Arithmetic.dor_eval]
  rfl

theorem zero_or_succ (C:Core A) (x:A.α) : x=A.zero∨∃ y,x=A.succ y := by
  let ρ:=env1 A A.zero
  apply (predD_exact A (push x ρ)).mp
  exact C.induction predD ρ ((predD_exact A _).mpr (Or.inl rfl))
    (fun y _=>(predD_exact A _).mpr (Or.inr ⟨y,rfl⟩)) x

theorem le_refl (C:Core A) (x:A.α) : leP A x x := ⟨A.zero,C.add0 x⟩
theorem zero_le (C:Core A) (x:A.α) : leP A A.zero x := ⟨x,zero_add A C x⟩
theorem succ_pos (C:Core A) (x:A.α) : ltP A A.zero (A.succ x) := ⟨x,zero_add A C _⟩
theorem lt_self_succ (C:Core A) (x:A.α) : ltP A x (A.succ x) :=
  ⟨A.zero,by rw [C.addS,C.add0]⟩
theorem not_lt_zero (C:Core A) (x:A.α) : ¬ltP A x A.zero := by
  rintro ⟨d,hd⟩
  rw [C.addS] at hd
  exact C.noZero _ hd

theorem lt_irrefl (C:Core A) (x:A.α) : ¬ltP A x x := by
  rintro ⟨d,hd⟩
  have he:A.add x (A.succ d)=A.add x A.zero := hd.trans (C.add0 x).symm
  exact C.noZero _ (add_cancel_left A C _ _ _ he)

theorem lt_le (x y:A.α) : ltP A x y→leP A x y := by
  rintro ⟨d,hd⟩
  exact ⟨A.succ d,hd⟩

theorem le_trans (C:Core A) (x y z:A.α) (hxy:leP A x y) (hyz:leP A y z) :
    leP A x z := by
  obtain ⟨a,ha⟩:=hxy
  obtain ⟨b,hb⟩:=hyz
  exact ⟨A.add a b,by rw [←add_assoc A C,ha,hb]⟩

theorem lt_le_trans (C:Core A) (x y z:A.α) (hxy:ltP A x y) (hyz:leP A y z) :
    ltP A x z := by
  obtain ⟨a,ha⟩:=hxy
  obtain ⟨b,hb⟩:=hyz
  refine ⟨A.add a b,?_⟩
  rw [←succ_add A C a b,←add_assoc A C,ha,hb]

theorem le_lt_trans (C:Core A) (x y z:A.α) (hxy:leP A x y) (hyz:ltP A y z) :
    ltP A x z := by
  obtain ⟨a,ha⟩:=hxy
  obtain ⟨b,hb⟩:=hyz
  refine ⟨A.add a b,?_⟩
  rw [←C.addS a b,←add_assoc A C,ha,hb]

theorem lt_trans (C:Core A) (x y z:A.α) (hxy:ltP A x y) (hyz:ltP A y z) :
    ltP A x z := lt_le_trans A C x y z hxy (lt_le A _ _ hyz)

theorem lt_succ_le (C:Core A) (x y:A.α) : ltP A x (A.succ y)↔leP A x y := by
  constructor
  · rintro ⟨d,hd⟩
    rw [C.addS] at hd
    exact ⟨d,C.inj _ _ hd⟩
  · rintro ⟨d,hd⟩
    exact ⟨d,by rw [C.addS,hd]⟩

theorem succ_le_lt (C:Core A) (x y:A.α) : leP A (A.succ x) y↔ltP A x y := by
  constructor <;> rintro ⟨d,hd⟩
  · refine ⟨d,?_⟩
    rw [C.addS]
    rw [succ_add A C] at hd
    exact hd
  · refine ⟨d,?_⟩
    rw [succ_add A C]
    rw [C.addS] at hd
    exact hd

theorem le_lt_or_eq (C:Core A) (x y:A.α) : leP A x y↔ltP A x y∨x=y := by
  constructor
  · rintro ⟨d,hd⟩
    rcases zero_or_succ A C d with h|⟨e,h⟩
    · right; rw [h,C.add0] at hd; exact hd
    · left; exact ⟨e,by rwa [←h]⟩
  · rintro (h|rfl)
    · exact lt_le A _ _ h
    · exact le_refl A C _

theorem lt_succ_cases (C:Core A) (x y:A.α) :
    ltP A x (A.succ y)↔ltP A x y∨x=y :=
  (lt_succ_le A C _ _).trans (le_lt_or_eq A C _ _)

theorem le_succ_cases (C:Core A) (x y:A.α) :
    leP A x (A.succ y)↔leP A x y∨x=A.succ y := by
  rw [le_lt_or_eq A C x (A.succ y),lt_succ_le A C]

theorem zero_or_pos (C:Core A) (x:A.α) : x=A.zero∨ltP A A.zero x := by
  rcases zero_or_succ A C x with h|⟨d,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,by rw [zero_add A C,←h]⟩

theorem pos_ne_zero (C:Core A) (x:A.α) (h:ltP A A.zero x) : x≠A.zero := by
  intro he; subst x; exact not_lt_zero A C _ h

-- Actual trichotomy through a literal PA formula, not an assumed linear order.
def trichD : DFormula :=
  dor (dlt (.var 1) (.var 0)) (dor (.eq (.var 1) (.var 0)) (dlt (.var 0) (.var 1)))

theorem trichD_exact (ρ:A.Env) :
    feval A ρ trichD↔ltP A (ρ 1) (ρ 0)∨ρ 1=ρ 0∨ltP A (ρ 0) (ρ 1) := by
  unfold trichD
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,dlt_eval_pure,dlt_eval_pure]
  rfl

theorem trichotomy (C:Core A) (x y:A.α) :
    ltP A x y∨x=y∨ltP A y x := by
  let ρ:=env1 A x
  have hs:∀ t,feval A (push t ρ) trichD ↔ ltP A x t∨x=t∨ltP A t x :=
    fun t=>trichD_exact A _
  have hb:feval A (push A.zero ρ) trichD := by
    apply (hs _).mpr
    rcases zero_or_pos A C x with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have step (t:A.α) (ht:feval A (push t ρ) trichD) :
      feval A (push (A.succ t) ρ) trichD := by
    apply (hs _).mpr
    rcases (hs _).mp ht with h|h|h
    · exact Or.inl ((lt_succ_cases A C _ _).mpr (Or.inl h))
    · exact Or.inl ((lt_succ_cases A C _ _).mpr (Or.inr h))
    · rcases (succ_le_lt A C t x).mpr h |> (le_lt_or_eq A C (A.succ t) x).mp with he|he
      · exact Or.inr (Or.inr he)
      · exact Or.inr (Or.inl he.symm)
  exact (hs _).mp (C.induction trichD ρ hb step y)

theorem le_total (C:Core A) (x y:A.α) : leP A x y∨leP A y x := by
  rcases trichotomy A C x y with h|rfl|h
  · exact Or.inl (lt_le A _ _ h)
  · exact Or.inl (le_refl A C _)
  · exact Or.inr (lt_le A _ _ h)

theorem le_antisymm (C:Core A) (x y:A.α) (hxy:leP A x y) (hyx:leP A y x) : x=y := by
  rcases trichotomy A C x y with h|h|h
  · exact False.elim (lt_irrefl A C x (lt_le_trans A C _ _ _ h hyx))
  · exact h
  · exact False.elim (lt_irrefl A C y (lt_le_trans A C _ _ _ h hxy))

theorem lt_not_le (C:Core A) (x y:A.α) (hlt:ltP A x y) : ¬leP A y x :=
  fun h=>lt_irrefl A C _ (lt_le_trans A C _ _ _ hlt h)

theorem not_lt_le (C:Core A) (x y:A.α) : ¬ltP A x y→leP A y x := by
  intro h
  rcases trichotomy A C x y with h'|he|h'
  · exact False.elim (h h')
  · subst y; exact le_refl A C _
  · exact lt_le A _ _ h'

theorem add_ge_left (x y:A.α) : leP A x (A.add x y) := ⟨y,rfl⟩
theorem add_ge_right (C:Core A) (x y:A.α) : leP A y (A.add x y) :=
  ⟨x,add_comm A C _ _⟩

theorem add_mono_left (C:Core A) (a b c:A.α) (h:leP A a b) :
    leP A (A.add c a) (A.add c b) := by
  obtain ⟨d,hd⟩:=h
  exact ⟨d,by rw [add_assoc A C,hd]⟩

theorem add_lt_mono_left (C:Core A) (a b c:A.α) (h:ltP A a b) :
    ltP A (A.add c a) (A.add c b) := by
  obtain ⟨d,hd⟩:=h
  exact ⟨d,by rw [add_assoc A C,hd]⟩

theorem add_le_cancel_left (C:Core A) (a b c:A.α)
    (h:leP A (A.add c a) (A.add c b)) : leP A a b := by
  obtain ⟨d,hd⟩:=h
  rw [add_assoc A C] at hd
  exact ⟨d,add_cancel_left A C _ _ _ hd⟩

theorem add_lt_cancel_left (C:Core A) (a b c:A.α)
    (h:ltP A (A.add c a) (A.add c b)) : ltP A a b := by
  obtain ⟨d,hd⟩:=h
  rw [add_assoc A C] at hd
  exact ⟨d,add_cancel_left A C _ _ _ hd⟩

theorem positive_mul (C:Core A) (x y:A.α)
    (hx:ltP A A.zero x) (hy:ltP A A.zero y) : ltP A A.zero (A.mul x y) := by
  obtain ⟨d,hd⟩:=hy
  rw [zero_add A C] at hd
  rw [←hd,C.mulS]
  exact lt_le_trans A C _ _ _ hx (add_ge_right A C _ _)

theorem mul_mono_left (C:Core A) (a b c:A.α) (h:leP A a b) :
    leP A (A.mul c a) (A.mul c b) := by
  obtain ⟨d,hd⟩:=h
  exact ⟨A.mul c d,by rw [←mul_add A C,hd]⟩

theorem mul_lt_mono_left (C:Core A) (a b c:A.α) (hc:ltP A A.zero c) (h:ltP A a b) :
    ltP A (A.mul c a) (A.mul c b) := by
  obtain ⟨d,hd⟩:=h
  obtain ⟨e,he⟩:=positive_mul A C c (A.succ d) hc (succ_pos A C _)
  rw [zero_add A C] at he
  exact ⟨e,by rw [he,←mul_add A C,hd]⟩

#print axioms zero_or_succ
#print axioms lt_succ_le
#print axioms succ_le_lt
#print axioms trichotomy
#print axioms le_antisymm
#print axioms positive_mul
#print axioms mul_lt_mono_left
end ATG.PAResearch.L2525
