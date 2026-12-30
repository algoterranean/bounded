import Std
namespace Z2011

def Dual := Bool × Bool

def mul (a b : Dual) : Dual :=
  (a.1 && b.1, (a.1 && b.2) ^^ (a.2 && b.1))

theorem square_zero : mul (false,true) (false,true) = (false,false) := rfl

theorem moment_product (a b : Bool) :
    mul (true,a) (true,b) = (true,a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem weighted_product (a b u v : Bool) :
    (mul (a,u) (b,v)).2 = ((a && v) ^^ (u && b)) := rfl

theorem isolated_fiber {W R : Type} (Val : W → Prop) (rho : W → R)
    (w : W) (hw : Val w)
    (isolate : ∀ x, Val x → rho x=rho w → x=w) :
    ∀ x, (Val x ∧ rho x=rho w) ↔ x=w := by
  intro x
  constructor
  · rintro ⟨h,hp⟩
    exact isolate x h hp
  · intro h
    subst x
    exact ⟨hw,rfl⟩

theorem actual_projection {A B : Type} (Old : A → Prop) (New : B → Prop)
    (lift : B → A) (safe : ∀ z, New z → Old (lift z))
    (z : B) (hz : New z) : Old (lift z) := safe z hz

theorem singleton_moment (b : Bool) :
    List.foldl (· ^^ ·) false [b] = b := by cases b <;> rfl

theorem checked_retrieval {A : Type} (Val : A → Prop) (a : A)
    (h : Val a) : ∃ w, Val w := ⟨a,h⟩

#print axioms square_zero
#print axioms moment_product
#print axioms weighted_product
#print axioms isolated_fiber
#print axioms actual_projection
#print axioms singleton_moment
#print axioms checked_retrieval
end Z2011
