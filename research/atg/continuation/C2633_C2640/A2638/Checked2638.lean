import Std
namespace ATG.Degree2638.Checked
theorem degree_charge (n b D t u k:Nat) (hD:0<D) (hu:u≤n)
    (hc:u≤b+D*t) (hk:k=0 ∨ (k-1)*D<n-b) : k≤t+(n-u) := by
  rcases hk with rfl|hk
  · omega
  have h1:n-b≤D*t+(n-u):=by omega
  have h2:D*t+(n-u)≤D*(t+(n-u)):=by
    rw [Nat.mul_add]
    have :=Nat.mul_le_mul_right (n-u) (show 1≤D by omega)
    simp at this
    omega
  by_cases hn:k≤t+(n-u)
  · exact hn
  · have hl:D*(t+(n-u))≤D*(k-1):=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm (k-1) D] at hk
    omega

theorem sparse_count_zero (c s k:Nat) (hb:c≤s) (hgap:s<2^k)
    (hd:2^k∣c):c=0:=by
  by_cases hc:c=0
  · exact hc
  · have hh:=Nat.le_of_dvd (show 0<c by omega) hd
    omega

theorem integer_budget_fiber (c s n b D t u k:Nat) (hD:0<D) (hu:u≤n)
    (hc:u≤b+D*t) (hk:k=0 ∨ (k-1)*D<n-b)
    (hdiv:2^(t+(n-u))∣c) (hb:c≤s) (hgap:s<2^k):c=0 := by
  apply sparse_count_zero c s k hb hgap
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (degree_charge n b D t u k hD hu hc hk)) hdiv

#print axioms degree_charge
#print axioms sparse_count_zero
#print axioms integer_budget_fiber
end ATG.Degree2638.Checked
