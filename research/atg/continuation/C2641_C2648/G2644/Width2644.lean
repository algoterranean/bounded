import Std
namespace ATG.G2644
/-- Exact width floor once the direct C-only solver consumes at most half
the assumed circuit lower bound and each checked witness costs <=2^k. -/
theorem residual_width (h k B P r H : Nat) (hh:0<h) (hk:k≤h-1)
    (hard:2^h≤H) (direct:B≤2^(h-1)) (per:P≤2^k)
    (sim:H≤B+r*P) :
    2^(h-1-k)≤r := by
  have he : 2^h = 2*2^(h-1) := by
    calc
      2^h = 2^((h-1)+1) := congrArg (fun t:Nat=>2^t) (by omega)
      _ = 2*2^(h-1) := by rw [Nat.pow_succ,Nat.mul_comm]
  have hp : 2^(h-1)≤r*P := by omega
  have hu : r*P≤r*2^k := Nat.mul_le_mul_left r per
  have ht := Nat.le_trans hp hu
  have hex : (h-1-k)+k=h-1:=by omega
  have he2 : 2^(h-1-k)*2^k=2^(h-1) := by rw [←Nat.pow_add,hex]
  rw [←he2] at ht
  exact Nat.le_of_mul_le_mul_right ht (Nat.two_pow_pos _)
/-- If per-witness overhead is at most one quarter of the exponent,
the width itself is exponential in at least half the hardness exponent. -/
theorem residual_half_width (h k B P r H : Nat) (hh:4≤h) (hk:4*k≤h)
    (hard:2^h≤H) (direct:B≤2^(h-1)) (per:P≤2^k)
    (sim:H≤B+r*P) :
    2^(h/2)≤r := by
  have hw:=residual_width h k B P r H (by omega) (by omega) hard direct per sim
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show h/2≤h-1-k by omega)) hw
#print axioms residual_width
#print axioms residual_half_width
end ATG.G2644
