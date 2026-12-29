import Std
namespace Root2343

theorem inverseHardLength (m j : Nat) (hj : 0 < j) (hm : 0 < m) :
    m^j ≤ m^(2*j) := by
  exact Nat.pow_le_pow_right hm (by omega)

theorem paidExponent (a j q : Nat) (h : 2*a < q*j) :
    2*a ≤ q*j := by omega

theorem largerChild (p a b : Int) (h : a+b=2*p) :
    p≤a ∨ p≤b := by omega

theorem approximateChoice (a b x y eps : Int)
    (ha : a-eps≤x ∧ x≤a+eps) (hb : b-eps≤y ∧ y≤b+eps)
    (h : y≤x) : b-2*eps≤a := by omega

theorem greedyStep (p a b eps : Int) (hm : a+b=2*p)
    (h : b-2*eps≤a) : p-eps≤a := by omega

theorem cumulativePositive (p e n : Nat) (h : n*e < p) :
    0 < p-n*e := Nat.sub_pos_of_lt h

theorem verifiedOutput {W : Type} (good : W → Prop) (w : W)
    (h : good w) : ∃ v, good v := ⟨w,h⟩

theorem hardFamilyContradiction {W : Type} (R : Nat → W → Prop)
    (alg : Nat → W) (hard : ∃ N, ∀ n≥N, ¬R n (alg n))
    (io : ∀ N, ∃ n≥N, R n (alg n)) : False := by
  obtain ⟨N,h⟩ := hard
  obtain ⟨n,hn,hr⟩ := io N
  exact h n hn hr

#print axioms inverseHardLength
#print axioms paidExponent
#print axioms largerChild
#print axioms approximateChoice
#print axioms greedyStep
#print axioms cumulativePositive
#print axioms verifiedOutput
#print axioms hardFamilyContradiction
end Root2343
