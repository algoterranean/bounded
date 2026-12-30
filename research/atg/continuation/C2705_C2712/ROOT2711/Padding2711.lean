import Std
namespace Padding2711

/-- A positive fiber is eventually solved by a candidate optimum, because
a fixed witness on that fiber can be hard-coded into a competing finder. -/
def fiberEventually (Pos : Nat → Prop) (Hit : Nat → Nat → Prop) :=
  ∀ m, Pos m → ∃ K, ∀ k ≥ K, Hit m k

/-- The first boundary argument does not require finding this boundary
uniformly. The competing algorithm merely tests the immediate next pad. -/
theorem step_boundary (P : Nat → Prop) (h0 : ¬ P 0) {K : Nat}
    (hK : P K) : ∃ k < K, ¬ P k ∧ P (k+1) := by
  induction K with
  | zero => exact False.elim (h0 hK)
  | succ K ih =>
    classical
    by_cases h : P K
    · obtain ⟨k,hk,hn,hp⟩ := ih h
      exact ⟨k,by omega,hn,hp⟩
    · exact ⟨K,by omega,h,hK⟩

/-- If there are infinitely many failed positive base seeds then there are
infinitely many distinct missed-to-hit pairs. Quantifying over m ensures
distinctness independently of how large the chosen padding k is. -/
theorem base_misses_force_boundaries
    (Pos : Nat → Prop) (Hit : Nat → Nat → Prop)
    (eventual : fiberEventually Pos Hit)
    (miss : ∀ M, ∃ m ≥ M, Pos m ∧ ¬ Hit m 0) :
    ∀ M, ∃ m ≥ M, ∃ k, Pos m ∧ ¬ Hit m k ∧ Hit m (k+1) := by
  intro M
  obtain ⟨m,hm,hp,hn⟩ := miss M
  obtain ⟨K,hK⟩ := eventual m hp
  obtain ⟨k,_,h0,h1⟩ := step_boundary (Hit m) hn (hK K (Nat.le_refl K))
  exact ⟨m,hm,k,hp,h0,h1⟩

/-- Absence of infinitely many one-step improvements forces cofinite correctness
on positive bases. Polynomial runtime is an independent ordinary fact about
the actual pairing and successor, not a condition hidden in the lemma. -/
theorem domination_forces_base
    (Pos : Nat → Prop) (Hit : Nat → Nat → Prop)
    (eventual : fiberEventually Pos Hit)
    (guard : ∃ M, ∀ m ≥ M, ∀ k, Pos m → Hit m (k+1) → Hit m k) :
    ∃ M, ∀ m ≥ M, Pos m → Hit m 0 := by
  obtain ⟨M,hM⟩ := guard
  refine ⟨M,?_⟩
  intro m hm hp
  classical
  by_cases h : Hit m 0
  · exact h
  · obtain ⟨K,hK⟩ := eventual m hp
    obtain ⟨k,_,h0,h1⟩ := step_boundary (Hit m) h (hK K (Nat.le_refl K))
    exact False.elim (h0 (hM m hm k hp h1))

/-- Domination against the immediate padding successor controls points whose
actual unary encoding is above the cutoff; in the pairing m ≤ code(m,k). -/
theorem code_cutoff_to_guard (Pos : Nat → Prop) (Hit : Nat → Nat → Prop)
    (code : Nat → Nat → Nat)
    (lower : ∀ m k, m ≤ code m k)
    (h : ∃ T, ∀ m k, T ≤ code m k → Pos m → Hit m (k+1) → Hit m k) :
    ∃ M, ∀ m ≥ M, ∀ k, Pos m → Hit m (k+1) → Hit m k := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,fun m hm k hp hh => hT m k (Nat.le_trans hm (lower m k)) hp hh⟩

/-- A concrete unary numeric pairing: a square shell contains (m,k) at its
index offset m. It is injective, grows polynomially, and base ≤ code. -/
def code (m k : Nat) : Nat := (m+k)*(m+k)+m+1

theorem code_lower (m k : Nat) : m ≤ code m k := by simp [code]; omega

theorem code_step (m k : Nat) : code m (k+1) ≤ 4 * code m k + 4 := by
  unfold code
  have h : m+k+1 = m+(k+1) := by omega
  rw [← h]
  have h2 : (m+k+1)*(m+k+1) = (m+k)*(m+k)+2*(m+k)+1 := by
    simp [Nat.add_mul,Nat.mul_add]; omega
  rw [h2]
  have he : m+k ≤ (m+k)*(m+k) := by
    by_cases h0 : m+k=0
    · simp [h0]
    · have hh : 1 ≤ m+k := by omega
      simpa using Nat.mul_le_mul_left (m+k) hh
  omega

theorem code_shell (m k : Nat) :
    (m+k)*(m+k) ≤ code m k-1 ∧ code m k-1 < (m+k+1)*(m+k+1) := by
  unfold code
  have he : (m+k+1)*(m+k+1) = (m+k)*(m+k)+2*(m+k)+1 := by
    simp [Nat.add_mul,Nat.mul_add]; omega
  rw [he]
  omega

theorem code_injective {m k a b : Nat} (h : code m k = code a b) :
    m = a ∧ k = b := by
  obtain ⟨hm,hn⟩ := code_shell m k
  obtain ⟨ha,hb⟩ := code_shell a b
  rw [h] at hm hn
  have he : m+k = a+b := by
    rcases Nat.lt_trichotomy (m+k) (a+b) with hl|he|hr
    · have hle : m+k+1 ≤ a+b := by omega
      have hh := Nat.mul_le_mul hle hle
      omega
    · exact he
    · have hle : a+b+1 ≤ m+k := by omega
      have hh := Nat.mul_le_mul hle hle
      omega
  unfold code at h
  rw [he] at h
  omega

/-- If every index has a timeout-bounded answer about its own support
eventually, a greedy diagonal can be run with a single exterior clock.
This predicate-level lemma handles the fixed-prefix skipped timeouts. -/
def Covered (A : Nat → Nat → Prop) (k n : Nat) :=
  ∃ i < k, A i n

def ValidPrefix (Ready : Nat → Nat → Prop) (k n : Nat) :=
  ∀ i < k, Ready i n

theorem ready_finite (Ready : Nat → Nat → Prop)
    (h : ∀ i, ∃ t, ∀ n ≥ t, Ready i n) :
    ∀ k, ∃ t, ∀ n ≥ t, ValidPrefix Ready k n := by
  intro k
  induction k with
  | zero => exact ⟨0,fun _ _ i hi => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu⟩ := h k
    refine ⟨max t u,?_⟩
    intro n hn i hi
    by_cases hik : i < k
    · exact ht n (by omega) i hik
    · have he : i = k := by omega
      rw [he]; exact hu n (by omega)

theorem gap_ready (A Ready : Nat → Nat → Prop)
    (miss : ∀ k t, ∃ n ≥ t, ¬ Covered A k n)
    (ready : ∀ i, ∃ t, ∀ n ≥ t, Ready i n) :
    ∀ k t, ∃ n ≥ t, ValidPrefix Ready k n ∧ ¬ Covered A k n := by
  intro k t
  obtain ⟨u,hu⟩ := ready_finite Ready ready k
  obtain ⟨n,hn,hm⟩ := miss k (max t u)
  exact ⟨n,by omega, hu n (by omega),hm⟩

#print axioms step_boundary
#print axioms base_misses_force_boundaries
#print axioms domination_forces_base
#print axioms code_cutoff_to_guard
#print axioms code_lower
#print axioms code_step
#print axioms code_shell
#print axioms code_injective
#print axioms ready_finite
#print axioms gap_ready
end Padding2711
