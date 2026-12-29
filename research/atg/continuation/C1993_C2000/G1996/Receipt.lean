import Std
namespace G1996
theorem conditionalUnit (s a : Bool) (h1 : !s || a = true)
    (h2 : !s || !a = true) : s = false := by
  cases s <;> cases a <;> simp_all
theorem contextResolve (c p q z : Bool)
    (h1 : c || p || z = true) (h2 : c || q || !z = true) :
    c || p || q = true := by
  cases c <;> cases p <;> cases q <;> cases z <;> simp_all
theorem deterministicTail {W Z : Type} (lift : W → Z) (proj : Z → W)
    (valid : Z → Prop) (round : ∀ z, valid z → lift (proj z) = z)
    (z : Z) (w : W) (hz : valid z) (same : proj z = w) : z = lift w := by
  rw [←same,round z hz]
theorem prefixEarlier {W Z : Type} (cmp : W → W → Prop)
    (cmpZ : Z → Z → Prop) (lift : W → Z) (proj : Z → W)
    (valid : Z → Prop) (hp : ∀ z w, valid z → cmpZ z (lift w) → cmp (proj z) w)
    (z : Z) (w : W) (hz : valid z) (hl : cmpZ z (lift w)) :
    cmp (proj z) w := hp z w hz hl
theorem recordProjection {W Z R : Type} (Val : W → Prop) (ValN : Z → Prop)
    (lift : W → Z) (proj : Z → W)
    (fwd : ∀ w, Val w → ValN (lift w))
    (back : ∀ z, ValN z → Val (proj z))
    (accept : R → Z → Prop) (z : Z) (r : R) (hz : ValN z) (_h : accept r z) :
    Val (proj z) := back z hz
#print axioms conditionalUnit
#print axioms contextResolve
#print axioms deterministicTail
#print axioms prefixEarlier
#print axioms recordProjection
end G1996
