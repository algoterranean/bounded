import Init
namespace Z2371

theorem prefixDensity (L k : Nat) (h : k ≤ L) :
    2^k * 2^(L-k) = 2^L := by
  rw [← Nat.pow_add]
  congr 1
  omega

theorem jointPrefixDensity (L k M j : Nat) (h : k≤L) (h' : j≤M) :
    (2^k*2^j)*(2^(L-k)*2^(M-j))=2^(L+M) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc (2^j), Nat.mul_comm (2^j) (2^(L-k)), Nat.mul_assoc (2^(L-k)), ← Nat.mul_assoc]
  rw [prefixDensity L k h, prefixDensity M j h', ← Nat.pow_add]

theorem earlierSamePolarity (F : Type) (sat : F→Bool) (g : Nat→F)
    (i j : Nat) (h : g i=g j) : sat (g i)=sat (g j) := by rw [h]

theorem genuineNoAccept (val : Bool) (h : val=false) : !val=true := by rw [h]; rfl

theorem wrongNegativeRejects (val : Bool) (h : val=true) : !val=false := by rw [h]; rfl

theorem fixedPrefixCharge (n k A B : Nat) (t : Nat) (ht : t≤ A*n^k+B*n^k) :
    t≤ (A+B)*n^k := by rw [Nat.add_mul]; exact ht

theorem atMostOnePerOldKey (A F : Type) (raw : A→F)
    (inj : ∀ a b, raw a=raw b→a=b) (key : F) (a b : A)
    (ha : raw a=key) (hb : raw b=key) : a=b := by
  apply inj
  exact ha.trans hb.symm

#print axioms atMostOnePerOldKey
#print axioms prefixDensity
#print axioms jointPrefixDensity
#print axioms earlierSamePolarity
#print axioms genuineNoAccept
#print axioms wrongNegativeRejects
#print axioms fixedPrefixCharge
end Z2371
