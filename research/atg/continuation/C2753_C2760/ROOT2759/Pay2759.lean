import Mathlib.Data.Nat.Log

namespace Pay2759

/-- Each FP step consumes a polynomial of accumulated actual physical length.
The proof-dependent exterior exponent can increase but still yields an
exponential in the outer marker's double length. -/
theorem paid_step (N K d s t : Nat) (hN : 1 ≤ N)
    (hs : s ≤ 2^(K*N)) (ht : t ≤ (s+2)^d) :
    t ≤ 2^(((K+2)*d)*N) := by
  have h1 : 1 ≤ 2^(K*N) := Nat.one_le_pow _ _ (by omega)
  have h2 : s+2 ≤ 4 * 2^(K*N) := by omega
  have h3 : 4 * 2^(K*N) = 2^(K*N+2) := by
    rw [Nat.pow_add]; simp [Nat.mul_comm]
  have h4 : K*N+2 ≤ (K+2)*N := by
    rw [Nat.add_mul]
    omega
  calc
    t ≤ (s+2)^d := ht
    _ ≤ (4 * 2^(K*N))^d := Nat.pow_le_pow_left h2 _
    _ = (2^(K*N+2))^d := by rw [h3]
    _ ≤ (2^((K+2)*N))^d := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h4) _
    _ = 2^(((K+2)*d)*N) := by rw [← Nat.pow_mul]; congr 1; ac_rfl

/-- A fixed finite dependency chain of arbitrary polynomial exponents has a
single exterior budget after all moves. -/
def budget : List Nat → Nat → Nat
  | [], K => K
  | d::ds, K => budget ds ((K+2)*d)

def chain : List Nat → Nat → Nat
  | [], s => s
  | d::ds, s => chain ds ((s+2)^d)

theorem chain_paid (ds : List Nat) (N K s : Nat) (hN : 1 ≤ N)
    (hs : s ≤ 2^(K*N)) : chain ds s ≤ 2^(budget ds K * N) := by
  induction ds generalizing K s with
  | nil => exact hs
  | cons d ds ih =>
    simp only [chain, budget]
    exact ih ((K+2)*d) ((s+2)^d) (paid_step N K d s _ hN hs (by rfl))

/-- Literal bit length of a positive natural. Iterated length pays the
outer represented value by an actual exponential marker length. -/
def bitLen (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

theorem log_marker_bound (s K N : Nat) (hs : s ≤ 2^(K*N)) :
    bitLen s ≤ K*N+1 := by
  unfold bitLen
  split
  · omega
  · have hpow := (Nat.log2_self_le (by omega : s ≠ 0)).trans hs
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hpow
    omega

theorem eventual_window (n N K : Nat) (hN : K+1 ≤ N)
    (hn : n ≤ K*N+1) : n ≤ N^2 := by
  have p : K*N+N ≤ N*N := by
    have h := Nat.mul_le_mul_right N hN
    simpa [Nat.add_mul] using h
  rw [Nat.pow_two]
  omega

theorem paid_marker_window (s n N K : Nat) (hN : K+1 ≤ N)
    (hs : s ≤ 2^(K*N)) (eq : n=bitLen s) : n≤N^2 := by
  exact eventual_window n N K hN (eq ▸ log_marker_bound s K N hs)

#print axioms paid_step
#print axioms chain_paid
#print axioms log_marker_bound
#print axioms eventual_window
#print axioms paid_marker_window
/-- Internally growing exponent can pay an exponential (in linear n)
actual evaluation, rather than a full padded clock. -/
theorem internal_degree_pays (n K N c runtime : Nat)
    (hsize : n ≤ K*N+1) (hclock : c*(K*N+2) ≤ 2^N)
    (hrun : runtime ≤ 2^(c*(n+1))) : runtime ≤ (n+2)^(2^N+1) := by
  have hn : n+1 ≤ K*N+2 := by omega
  have hc : c*(n+1) ≤ 2^N := (Nat.mul_le_mul_left c hn).trans hclock
  calc
    runtime ≤ 2^(c*(n+1)) := hrun
    _ ≤ 2^(2^N) := Nat.pow_le_pow_right (by decide) hc
    _ ≤ 2^(2^N+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (n+2)^(2^N+1) := Nat.pow_le_pow_left (by omega) _

/-- With the actual correct halt and actual positive witness, neither
proposed failure polarity is true. -/
theorem correct_halt_defeats {W : Type} (Val : W → Bool) (out : Bool)
    (good : Bool) (hg : good = true)
    (hc : out = true ↔ ∃ z, Val z = true) (default : W) :
    ∃ z, ∀ w, ¬ (good = false ∨ (out = false ∧ Val w = true) ∨
                                     (out = true ∧ Val z = false)) := by
  cases out with
  | false =>
    refine ⟨default, ?_⟩
    intro w hw
    rcases hw with h|h|h
    · simp [hg] at h
    · have hv := hc.mpr ⟨w,h.2⟩
      cases hv
    · cases h.1
  | true =>
    obtain ⟨z,hz⟩ := hc.mp rfl
    refine ⟨z, ?_⟩
    intro w hw
    rcases hw with h|h|h
    · simp [hg] at h
    · cases h.1
    · rw [hz] at h; cases h.2

#print axioms internal_degree_pays
#print axioms correct_halt_defeats
end Pay2759
