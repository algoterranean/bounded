import Mathlib.Data.Finset.Card
namespace ATG.Retention3259

/-- After freezing independent data, an adversary output factoring
through bounded retained metadata has at most as many possible
nonce values as metadata strings. No metadata/nonce independence. -/
theorem image_bound {S R:Type} [DecidableEq R]
    (states:Finset S)(out:S→R)(M:Nat)(h:states.card≤2^(M+1)) :
    (states.image out).card≤2^(M+1) :=
  (Finset.card_image_le).trans h

theorem nonce_tail {S R:Type} [DecidableEq R]
    (states:Finset S)(out:S→R)(M n h:Nat)
    (hm:states.card≤2^(M+1))(hh:M+1+n≤h) :
    (states.image out).card*2^n≤2^h := by
  have hc:=image_bound states out M hm
  calc
    (states.image out).card*2^n≤2^(M+1)*2^n := Nat.mul_le_mul_right _ hc
    _ = 2^(M+1+n) := (Nat.pow_add 2 (M+1) n).symm
    _ ≤ 2^h := Nat.pow_le_pow_right (by decide) hh

#print axioms image_bound
#print axioms nonce_tail
end ATG.Retention3259
