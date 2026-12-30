import Std
namespace R2793

-- Outer input/code size paid by B. Once a stage's total prior envelope
-- is B^s, an ordinary source term costs fixed c, and the physical
-- teacher record costs a fixed power of the candidate's degree-d time.
theorem one_stage_horizon (B s c a d F H P : Nat)
    (hp : P ≤ B^s)
    (hf : F ≤ (B*P)^c)
    (hh : H ≤ (B*F)^(a*(d+1))) :
    F ≤ B^((s+1)*c) ∧
      H ≤ B^(((s+1)*c+1)*(a*(d+1))) := by
  have hbp : B*P ≤ B^(s+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (B^s) B]
    exact Nat.mul_le_mul_left B hp
  have hf' : F≤B^((s+1)*c) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans hf (Nat.pow_le_pow_left hbp c)
  have hbf : B*F≤B^((s+1)*c+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (B^((s+1)*c)) B]
    exact Nat.mul_le_mul_left B hf'
  refine ⟨hf',?_⟩
  rw [Nat.pow_mul]
  exact Nat.le_trans hh (Nat.pow_le_pow_left hbf _)

-- Uniform finite term-DAG recursion: a polynomial in the physical
-- degree multiplies the log-envelope exponent at each fixed stage.
def exponents (c a d : Nat) : Nat→Nat
  | 0 => 1
  | j+1 => ((exponents c a d j+1)*c+1)*(a*(d+1))

theorem envelope_recursion (B c a d : Nat) (P : Nat→Nat)
    (h0 : P 0≤B)
    (hs : ∀ j,P (j+1)≤(B*(B*P j)^c)^(a*(d+1))) :
    ∀ j,P j≤B^(exponents c a d j) := by
  intro j
  induction j with
  | zero => simpa [exponents] using h0
  | succ j ih =>
    exact (one_stage_horizon B (exponents c a d j) c a d
       ((B*P j)^c) (P (j+1)) (P j) ih (Nat.le_refl _) (hs j)).2

-- Finite winning-disjunction impossibility when all queried actual
-- candidates have genuine correct teacher responses. This is only the
-- logical core, not an object-PV Herbrand proof checker.
theorem no_win_on_correct_play {n : Nat} (Bad : Fin n→Prop)
    (hproof : ∃ i,Bad i) (hreal : ∀ i,¬Bad i) : False := by
  obtain ⟨i,hi⟩ := hproof
  exact hreal i hi

-- Why bounding teacher record independently of candidate physical
-- size can make a truncated game completely vacuous.
theorem overlong_candidate_fails {T : Type}
    (Good : T→Prop) (size : T→Nat) (raw cap : Nat)
    (hphysical : ∀ t, Good t→raw≤size t) (hl : cap<raw) :
    ∀ t, size t≤cap → ¬Good t := by
  intro t ht hg
  exact Nat.not_lt_of_ge (Nat.le_trans (hphysical t hg) ht) hl

#print axioms one_stage_horizon
#print axioms envelope_recursion
#print axioms no_win_on_correct_play
#print axioms overlong_candidate_fails
end R2793
