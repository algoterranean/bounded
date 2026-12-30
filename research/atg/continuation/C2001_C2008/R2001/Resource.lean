import Std
namespace R2001

theorem maskPersistence (S T : Nat → Prop) (h : ∀ n, T n → S n)
    (g : Nat → Prop) (old : ∀ n, S n → g n) :
    ∀ n, T n → g n := fun n ht => old n (h n ht)

theorem taggedSound {W C : Type} (val : W → Prop) (neg : C → Prop)
    (h : ∀ c, neg c → ∀ w, ¬val w) (c : C) (hc : neg c) :
    ¬∃ w,val w := by
  intro hw
  obtain ⟨w,hh⟩ := hw
  exact h c hc w hh

theorem carrierAdmission {W : Type} (member : W → Prop) (fuel : W)
    (run : W → W) (h : ∀ x, member x → member (run x))
    (hf : member fuel) : member (run fuel) := h fuel hf

theorem cutoffPay (elapsed n : Nat) (h : elapsed < 2^n) :
    elapsed < 2^n := h

theorem degreeCap (base n : Nat) (h : 2 ≤ base) : 2^n ≤ base^n :=
  Nat.pow_le_pow_left h n

theorem cutoffComposition (elapsed packet cap : Nat)
    (h : elapsed ≤ packet) (hp : packet ≤ cap) :
    elapsed ≤ cap := Nat.le_trans h hp

#print axioms maskPersistence
#print axioms taggedSound
#print axioms carrierAdmission
#print axioms cutoffPay
#print axioms degreeCap
#print axioms cutoffComposition
end R2001
