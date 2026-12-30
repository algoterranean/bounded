import Syndrome2796
namespace ATG.Width2804
open ATG.Syndrome2796

variable {α β σ : Type*}

/-- For a separator of k crossing edges with at most 2^d states each,
    all chosen crossing labels can be padded to Fin ((2^d)^k).
    Exact field-general syndrome factorization then charges the cut. -/
theorem cut_bits {F:Type*} [Field F] [DecidableEq σ]
    (j k d:Nat) (L:α→σ)(R:β→σ)
    (s:Fin (2^j)→σ) (hi:Function.Injective s)
    (x:Fin (2^j)→α)(y:Fin (2^j)→β)
    (hx:∀i,L (x i)=s i)(hy:∀i,R (y i)=s i)
    (A:α→Fin ((2^d)^k)→F)(B:Fin ((2^d)^k)→β→F)
    (hf:∀a b, (∑ z:Fin ((2^d)^k),A a z*B z b)=(if L a=R b then 1 else 0)) :
    j≤d*k := by
  have h : 2^j ≤ (2^d)^k := by
    simpa using factor_width L R s hi x y hx hy A B hf
  rw [←Nat.pow_mul] at h
  by_cases h0:j≤d*k
  · exact h0
  · have hc : 2^(d*k)<2^j := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

#print axioms cut_bits
end ATG.Width2804
