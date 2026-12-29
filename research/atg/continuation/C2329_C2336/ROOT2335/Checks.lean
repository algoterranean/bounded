import Std
namespace Root2335

theorem oneHotLength (T a : Nat) (h : a ≤ T) : a+1+(T-a)=T+1 := by omega

theorem tailLength (T t0 R : Nat) (h : t0 ≤ T) :
    (t0+1)*R+(T-t0)*R=(T+1)*R := by
  rw [← Nat.add_mul]
  congr 1
  omega

theorem clockLength (d T : Nat) : d*(T+1)+(T+1)+1=(d+1)*(T+1)+1 := by
  rw [Nat.add_mul, Nat.one_mul]

theorem foldConcat {S A : Type} (f : S → A → S) (s : S) (u v : List A) :
    (u++v).foldl f s = v.foldl f (u.foldl f s) := List.foldl_append

theorem grammarRepeat {S : Type} (op : S → S → S) (a b c : S)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) :
    op (op a b) c = op a (op b c) := assoc a b c

theorem noUpgrade {F W P : Type} (Val : F → W → Prop)
    (recover : P → W) (f : F) (forecast actual : P)
    (eq : forecast=actual) (miss : ¬Val f (recover forecast))
    (late : Val f (recover actual)) : False := by
  rw [← eq] at late
  exact miss late

theorem frozenMask {A B : Type} (project : A → B) (a b : A)
    (h : project a=project b) (obs : B → Nat) :
    obs (project a)=obs (project b) := congrArg obs h

#print axioms oneHotLength
#print axioms tailLength
#print axioms clockLength
#print axioms foldConcat
#print axioms grammarRepeat
#print axioms noUpgrade
#print axioms frozenMask
end Root2335
