import Std
namespace A2021
theorem gluing_value (a b c d : Bool)
    (h : Bool.xor a b = Bool.xor c d) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Bool.xor]
theorem overlap {V : Type} (P R I : V → Prop) (f g : V → Bool)
    (hinc : ∀ x, P x → R x → I x)
    (hcompat : ∀ x, I x → f x = g x) :
    ∀ x, P x → R x → f x = g x := by
  intro x hp hr
  exact hcompat x (hinc x hp hr)
theorem transition {A B : Type} (reachable : A → Prop) (feasible : B → Prop)
    (localCheck : A → B → Prop)
    (extend : ∀ a b, reachable a → localCheck a b → feasible b)
    (restrict : ∀ b, feasible b → ∃ a, reachable a ∧ localCheck a b) :
    ∀ b, feasible b ↔ ∃ a, reachable a ∧ localCheck a b := by
  intro b
  constructor
  · exact restrict b
  · intro h
    obtain ⟨a, ha, hab⟩ := h
    exact extend a b ha hab
#print axioms gluing_value
#print axioms overlap
#print axioms transition
theorem xor_glue {V : Type} (op : V → V → V)
 (P R : V → Prop) (f g : V → Bool)
 (cross : ∀ p q p' q', op p q = op p' q' → op p p' = op q q')
 (pclosed : ∀ p p', P p → P p' → P (op p p'))
 (rclosed : ∀ q q', R q → R q' → R (op q q'))
 (fadd : ∀ p p', P p → P p' → f (op p p') = Bool.xor (f p) (f p'))
 (gadd : ∀ q q', R q → R q' → g (op q q') = Bool.xor (g q) (g q'))
 (agree : ∀ x, P x → R x → f x = g x)
 (p q p' q' : V) (hp:P p) (hq:R q) (hp':P p') (hq':R q')
 (h : op p q = op p' q') :
 Bool.xor (f p) (g q) = Bool.xor (f p') (g q') := by
  have hx := cross p q p' q' h
  have hr := rclosed q q' hq hq'
  have hi := agree (op p p') (pclosed p p' hp hp') (hx.symm ▸ hr)
  rw [hx] at hi
  have hh : Bool.xor (f p) (f p') = Bool.xor (g q) (g q') := by
    rw [← fadd p p' hp hp', ← gadd q q' hq hq', hx]
    exact hi
  generalize f p = a at *
  generalize f p' = b at *
  generalize g q = c at *
  generalize g q' = d at *
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Bool.xor]
#print axioms xor_glue
end A2021
