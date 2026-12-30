import Std
namespace ROOT1415Catalog

theorem local_boolean_product (a b c d x : Fin 3) (hx : x = 0 ∨ x = 1) :
    (a + b*x)*(c + d*x) = a*c + (a*d+b*c+b*d)*x := by
  rcases hx with h | h
  · subst x
    revert a b c d
    decide
  · subst x
    revert a b c d
    decide

inductive Deriv {P : Type} (base : P → Prop) (add mul : P → P → P)
    (allowed : P → Prop) : P → Prop
  | ax : ∀ p, base p → Deriv base add mul allowed p
  | sum : ∀ p q, Deriv base add mul allowed p → Deriv base add mul allowed q →
      Deriv base add mul allowed (add p q)
  | prod : ∀ p q, Deriv base add mul allowed p → allowed q →
      Deriv base add mul allowed (mul p q)

theorem sound_catalog {P : Type} (base : P → Prop) (add mul : P → P → P)
    (allowed vanish : P → Prop)
    (hb : ∀ p, base p → vanish p)
    (ha : ∀ p q, vanish p → vanish q → vanish (add p q))
    (hm : ∀ p q, vanish p → allowed q → vanish (mul p q))
    (p : P) (hp : Deriv base add mul allowed p) : vanish p := by
  induction hp with
  | ax p h => exact hb p h
  | sum p q _ _ ip iq => exact ha p q ip iq
  | prod p q _ h ip => exact hm p q ip h

theorem no_nonzero_valid {P : Type} (base : P → Prop) (add mul : P → P → P)
    (allowed vanish : P → Prop)
    (hb : ∀ p, base p → vanish p)
    (ha : ∀ p q, vanish p → vanish q → vanish (add p q))
    (hm : ∀ p q, vanish p → allowed q → vanish (mul p q))
    (one : P) (nonzero : ¬vanish one) : ¬Deriv base add mul allowed one :=
  fun h => nonzero (sound_catalog base add mul allowed vanish hb ha hm one h)

#print axioms local_boolean_product
#print axioms sound_catalog
#print axioms no_nonzero_valid
end ROOT1415Catalog
