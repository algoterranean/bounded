import Std
namespace G1980
theorem minSum {A B : Type} (costA : A → Nat) (costB : B → Nat)
    (a : A) (b : B) (ha : ∀ x, costA a ≤ costA x) (hb : ∀ x, costB b ≤ costB x)
    (x : A) (y : B) : costA a+costB b ≤ costA x+costB y :=
  Nat.add_le_add (ha x) (hb y)
theorem weightedQuotient {X Y : Type} (f : X → Option Nat) (q : X → Y)
    (g : Y → Option Nat) (fact : ∀ x, f x = g (q x))
    (a b : X) (h : q a = q b) : f a = f b := by
  rw [fact a, fact b, h]
theorem projectionMin {W V : Type} (val : W → Prop) (core : V → Prop)
    (cost : W → Nat) (c : V → Nat) (project : W → V) (lift : V → W)
    (lower : ∀ w, val w → core (project w) ∧ c (project w) ≤ cost w)
    (exactLift : ∀ v, core v → val (lift v) ∧ cost (lift v) = c v)
    (v : V) (hv : core v) (min : ∀ x, core x → c v ≤ c x) :
    val (lift v) ∧ ∀ w, val w → cost (lift v) ≤ cost w := by
  obtain ⟨h,eq⟩ := exactLift v hv
  refine ⟨h,?_⟩
  intro w hw
  rw [eq]
  exact Nat.le_trans (min (project w) (lower w hw).1) (lower w hw).2
theorem noDoubleCost (a b c d : Nat) (ha : a = b) (hc : c = d) : a+c=b+d := by
  rw [ha,hc]
theorem pinSplit {X : Type} (P S : X → Prop) (add : X → X → X)
    (p s kp ks : X) (hp : P p) (hs : S s) (hkp : P kp) (hks : S ks)
    (pc : ∀ x y, P x → P y → P (add x y))
    (sc : ∀ x y, S x → S y → S (add x y)) (eq : add p kp = add s ks) :
    P (add p kp) ∧ S (add p kp) := ⟨pc p kp hp hkp,eq ▸ sc s ks hs hks⟩
#print axioms minSum
#print axioms weightedQuotient
#print axioms projectionMin
#print axioms noDoubleCost
#print axioms pinSplit
end G1980
