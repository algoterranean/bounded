import Std
namespace ROOT2239
theorem markov_scaled (bad total d c : Nat) (hd: 0 < d)
    (h : bad*d ≤ total*c) : bad ≤ total*c/d := by
  exact (Nat.le_div_iff_mul_le hd).2 h
theorem tail_budget (bad total k : Nat)
    (h : bad * (200*k) ≤ total) : bad*(100*k) ≤ total := by
  have h' : bad*(100*k) ≤ bad*(200*k) := Nat.mul_le_mul_left bad (by omega)
  exact Nat.le_trans h' h
theorem union_failure (fail low high cap : Nat)
    (h : fail ≤ low+high) (hl : low ≤ cap) (hh : high ≤ cap) :
    fail ≤ 2*cap := by omega
theorem hybrid_transfer (total good failed invertBad freshLoss : Nat)
    (h : total ≤ good+failed+invertBad+freshLoss)
    (h1 : failed*100 ≤ total)
    (h2 : invertBad*100 ≤ 10*total)
    (h3 : freshLoss*100 ≤ 10*total) : 79*total ≤ 100*good := by omega
theorem first_hit_valid {S : Type} (s : S) (draws : List S)
    (P : S → Prop) (legal : ∀ x ∈ draws, P x)
    (hit : s ∈ draws) : P s := legal s hit
theorem response_from_verified_seed {S Z R P : Type} (g : S → Z × R × P)
    (ok : Z → R → P → Prop) (valid : ∀ s, ok (g s).1 (g s).2.1 (g s).2.2)
    (s : S) (z : Z) (r : R) (hz : (g s).1=z) (hr : (g s).2.1=r) :
    ∃ p, ok z r p := by
  exact ⟨(g s).2.2, by rw [←hz,←hr]; exact valid s⟩
theorem depth_budget (ep ev depth eta beta : Nat)
    (hp : ep ≤ depth*(eta+beta)) (hv : ev ≤ ep+eta+beta) :
    ev ≤ (depth+1)*(eta+beta) := by
  rw [Nat.add_mul]
  simp
  omega
-- Number of independent-seed strings with a particular first matching draw,
-- allowing arbitrary trailing draws. All successful subtypes share this weight.
def firstHitWeight (N B : Nat) : Nat → Nat
 | 0 => 0
 | t+1 => N^t+B*firstHitWeight N B t
theorem retry_partition (N B H : Nat) (partition : H+B=N) (t : Nat) :
    H*firstHitWeight N B t+B^t=N^t := by
  induction t with
  | zero => simp [firstHitWeight]
  | succ t ih =>
    simp only [firstHitWeight, Nat.pow_succ]
    calc
      H*(N^t+B*firstHitWeight N B t)+B^t*B
        = H*N^t+(H*firstHitWeight N B t+B^t)*B := by grind
      _ = H*N^t+N^t*B := by rw [ih]
      _ = N^t*N := by rw [←partition]; grind
theorem equal_subtype_weight (N B t a b : Nat) (equal : a=b) :
    a*firstHitWeight N B t=b*firstHitWeight N B t := by rw [equal]
#print axioms retry_partition
#print axioms equal_subtype_weight
#print axioms depth_budget
#print axioms markov_scaled
#print axioms tail_budget
#print axioms union_failure
#print axioms hybrid_transfer
#print axioms first_hit_valid
#print axioms response_from_verified_seed
end ROOT2239
